// Unwrapped rotors with event detection from positions. C++17, assertions on.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <iomanip>
#include <iostream>
using namespace std;

constexpr int M=4, N=2*M;
using Four=array<double,4>;
using Eight=array<double,N>;
constexpr double pi=3.14159265358979323846;
struct State {
    array<Four,N> q{}, v{};
    double wave=0;
};
State add(State z,const State& f,double h){
    for(int i=0;i<N;i++) for(int j=0;j<4;j++){
        z.q[i][j]+=h*f.q[i][j];
        z.v[i][j]+=h*f.v[i][j];
    }
    z.wave+=h*f.wave;
    return z;
}
double gear(const Four& q){return q[0]-q[1]+q[2]-q[3];}
double sgn(double x){return (x>0)-(x<0);}

struct Race {
    double k,H,W;
    Eight a{},b{},initial{},first{};
    array<bool,N> pulling{};
    State y;
    double t=0, maxerr=0;
    bool full=false;
    int adj(int i,int d) const {return i/M*M+(i%M+M+d)%M;}
    double weight(int i,int j,int l) const {
        return (j%2==l%2)?b[i]:(a[i]-b[i])/2;
    }
    double raw(int i,const Four& q) const {
        double out=0;
        for(int j=0;j<4;j++) for(int l=0;l<j;l++)
            out+=weight(i,j,l)*abs(q[j]-q[l]);
        return out;
    }
    Four projected(Four q) const {
        double p=gear(q);
        for(int j=0;j<4;j++) q[j]-=(j%2?-1:1)*p/4;
        return q;
    }
    double work(const State& z,int team) const {
        double w=0;
        for(int i=M*team;i<M*(team+1);i++) w+=max(0.,raw(i,z.q[i])-H);
        return w;
    }
    double energy(const State& z) const {
        double e=z.wave+min(W,work(z,0)+work(z,1));
        for(int i=0;i<N;i++){
            double c=cos(gear(z.q[i]))+cos(gear(z.q[adj(i,1)]));
            e+=.5-c*c/8+k*max(0.,H-raw(i,projected(z.q[i])));
            for(double v:z.v[i]) e+=2*v*v;
        }
        return e;
    }
    State deriv(const State& z) const {
        State dy;
        dy.q=z.v;
        for(int i=0;i<N;i++){
            double p=gear(z.q[i]), r=gear(z.v[i]);
            double g=-sin(p)*(2*cos(p)+cos(gear(z.q[adj(i,1)]))+
                       cos(gear(z.q[adj(i,-1)])))/4-2*r;
            dy.wave+=2*r*r;
            Four f{};
            Four q=pulling[i]?z.q[i]:projected(z.q[i]);
            double scale=pulling[i]?(full?0.:-1.):k;
            for(int j=0;j<4;j++) for(int l=0;l<j;l++){
                double w=scale*weight(i,j,l)*sgn(q[j]-q[l]);
                f[j]+=w;
                f[l]-=w;
            }
            if(!pulling[i]) f=projected(f);
            for(int j=0;j<4;j++) dy.v[i][j]=(f[j]+(j%2?-g:g))/4;
        }
        return dy;
    }
    State step(double h) const {
        State r=deriv(y),s=deriv(add(y,r,h/2)),u=deriv(add(y,s,h/2)),v=deriv(add(y,u,h));
        return add(add(add(add(y,r,h/6),s,h/3),u,h/3),v,h/6);
    }
    bool event(const State& z) const {
        if(!full && work(z,0)+work(z,1)>=W) return true;
        for(int i=0;i<N;i++) if(!pulling[i] && raw(i,z.q[i])>=H) return true;
        return false;
    }
    Race(double K,double cap,double amp,int polarity,bool weighted,int firstCount=4,int secondCount=2):
        k(K),H(2.5/K),W(cap){
        Four d={1.,-.35,.9,-.6};
        for(int i=0;i<N;i++){
            b[i]=sqrt(1+(weighted?.1*(1+i%M):0.));
            a[i]=sqrt(10-b[i]*b[i]);
            double p=pi/2-polarity*amp*d[i%M];
            int r=i<M?firstCount:secondCount;
            initial[i]=.05+(i%M<r?1.6/r:0.);
            double ratio=.2+.1*(i%5);
            double u=initial[i]/(2*(a[i]+ratio*b[i])),v=u*ratio;
            if(i%3==0) swap(u,v);
            if(i%2==0) u=-u;
            if(i%3==1) v=-v;
            y.q[i]={p/4+u,-p/4+v,p/4-u,-p/4-v};
            assert(abs(raw(i,projected(y.q[i]))-initial[i])<1e-12);
            assert(raw(i,y.q[i])<H);
        }
    }
    double run(double h,int polarity,bool report){
        const double init=energy(y);
        double stop=-1,share=-1;
        for(int count=0;count<100000;count++){
            double dt=h;
            if(event(step(h))){
                double lo=0,hi=h;
                for(int l=0;l<45;l++){
                    double mid=(lo+hi)/2;
                    if(event(step(mid))) hi=mid; else lo=mid;
                }
                dt=hi;
            }
            y=step(dt);
            t+=dt;
            for(int i=0;i<N;i++) if(!pulling[i] && raw(i,y.q[i])>=H-1e-11){
                double Y=raw(i,projected(y.q[i]));
                assert(abs(Y-H)<1e-9);
                pulling[i]=true;
                first[i]=t;
                assert(abs(k*t-sqrt(1-.4*k*initial[i]))<1e-9);
            }
            if(!full && work(y,0)+work(y,1)>=W-1e-11){
                full=true;
                stop=t;
                share=work(y,0)/W;
                for(int group=0;group<2;group++){
                    double predicted=0;
                    for(int i=group*M;i<(group+1)*M;i++){
                        double tau=sqrt(1-.4*k*initial[i])/k, s=max(0.,t-tau);
                        predicted+=5*(k*tau*s-s*s/2);
                    }
                    assert(abs(predicted-work(y,group))<1e-8);
                }

            }
            maxerr=max(maxerr,abs(energy(y)-init));
            if(full && t>stop+40){
                for(int i=0;i<N;i++){
                    double u=abs(y.v[i][0]-y.v[i][2])/2;
                    double v=abs(y.v[i][1]-y.v[i][3])/2;
                    double rate=k*first[i]-max(0.,stop-first[i]);
                    assert(abs(max(u,v)-a[i]*rate/4)<1e-8);
                    assert(abs(min(u,v)-b[i]*rate/4)<1e-8);
                    assert(abs(cos(gear(y.q[i]))-polarity)<1e-8);
                }
                assert(maxerr<1e-6);
                if(report) cout<<"k "<<k<<" W "<<W<<" sign "<<polarity
                    <<" weighted "<<(a[0]!=3)<<" stop "<<stop<<" aligned share "<<share
                    <<" ledger error "<<maxerr<<"\n";
                return share;
            }
        }
        assert(false);
        return 0;
    }
};

int main(){
    cout<<setprecision(12);
    for(double k:{.05,.025}) for(double w:{.25,4.375}){
        double baseline=-1;
        for(bool weighted:{false,true}) for(int sign:{-1,1}){
            double x=Race(k,w,.05,sign,weighted).run(.02,sign,false);
            double z=Race(k,w,.05,sign,weighted).run(.01,sign,true);
            assert(abs(z-x)<1e-8);
            if(w<.5) assert(z<1e-8); else assert(z>.5);
            if(baseline<0) baseline=z;
            assert(abs(z-baseline)<1e-8);
        }
    }
    for(double w:{2.7,2.84,3.0}){
        int winner=w<2.77?2:(w>2.90?4:3);
        for(int rival=2;rival<=4;rival++) if(rival!=winner){
            double x=Race(.05,w,.05,1,true,winner,rival).run(.01,1,false);
            assert(x>.5);
            cout<<"capacity "<<w<<" winner "<<winner<<" against "<<rival<<" share "<<x<<"\n";
        }
    }
}
