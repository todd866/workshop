// C++17. Integrate the 10 physical rotors and 5 selectors plus one free reaction rotor after eliminating
// massless loads and outgoing lines. Keep assertions enabled.
#include <array>
#include <cassert>
#include <cmath>
#include <complex>
#include <iostream>
#include <algorithm>
#include <iomanip>
using namespace std;
using Z=complex<double>;
constexpr int n=5, k=3*n+1;
using State=array<double,2*k+1>;
using Row=array<double,n>;
bool flat=false,connected=true;
double fee(int i){return flat ? .06 : .04+.01*i;}
const double pi=acos(-1.);
int nexti(int j){ return (j+1)%n; }
int prev(int j){ return (j+n-1)%n; }
double port(const State& s,int i,int off=0){
    return s[off+i]+s[off+nexti(i)]+s[off+n+i];
}
struct Eval {
    Row w{},v{};
    array<Z,n> u{};
    Z x{},y{},avg{};
    double m=0, energy=0, omega=0;
    Eval(const State& s){
        Z left{},right{};
        for(int i=0;i<n;i++){
            w[i]=pow(sin(s[2*n+i]),2);
            u[i]=polar(1.,port(s,i));
            v[i]=port(s,i,k);
            omega+=v[i]/n;
            m+=w[i]/n;
            left+=w[i]*u[i]/double(n);
            right+=(1-w[i])*u[i]/double(n);
            avg+=u[i]/double(n);
        }
        double det=1.25+m*(1-m);
        x=((1.75-m)*left+.25*right)/det;
        y=((.75+m)*right+.25*left)/det;
        energy=.25*(norm(x)+norm(y))+.125*norm(x-y);
        for(int i=0;i<n;i++){
            energy+=(w[i]*fee(i)+
                .5*(w[i]*norm(u[i]-x)+(1-w[i])*norm(u[i]-y)))/n;
        }
        for(int i=k;i<2*k;i++)energy+=s[i]*s[i]/(2*n);
    }
};
State rhs(const State& s){
    Eval b(s);
    Row f{};
    State out{};
    for(int i=0;i<k;i++)out[i]=s[k+i];
    for(int i=0;i<n;i++){
        Z h=b.w[i]*b.x+(1-b.w[i])*b.y;
        f[i]=imag(conj(b.u[i])*h)-
            (2*b.v[i]-b.v[nexti(i)]-b.v[prev(i)])*.10;
        double r=s[k+2*n+i];
        out[k+2*n+i]=-sin(2*s[2*n+i])*(fee(i)+
            .5*(norm(b.u[i]-b.x)-norm(b.u[i]-b.y)))-.4*r;
        if(connected){
            double F=sin(2*s[2*n+i]), D=2*cos(2*s[2*n+i]);
            double t=port(s,i)-s[k-1];
            double zd=D*r*sin(t)+F*cos(t)*(b.v[i]-s[2*k-1]);
            double tau=-F*cos(t)*zd;
            f[i]+=tau;
            out[2*k-1]-=tau;
            out[k+2*n+i]-=D*sin(t)*zd;
            out[2*k]+=zd*zd/n;
        }
        out[2*k]+=(.10*pow(b.v[i]-b.v[nexti(i)],2)+.4*r*r)/n;
    }
    for(int i=0;i<n;i++){
        out[k+i]=f[i]+f[prev(i)];
        out[k+n+i]=f[i];
    }
    return out;
}
State add(State a, const State& b,double h){
    for(int i=0;i<=2*k;i++)a[i]+=h*b[i];
    return a;
}
void step(State& s,double h){
    auto a=rhs(s), b=rhs(add(s,a,h/2));
    auto c=rhs(add(s,b,h/2)), d=rhs(add(s,c,h));
    for(int j=0;j<=2*k;j++)s[j]+=h*(a[j]+2*b[j]+2*c[j]+d[j])/6;
}

double coefficient(bool left){
    double mu=(sqrt(5.)-1)/2, K=.6*(3+mu);
    Row u={0,1,mu,-mu,-1};
    double sum=0;
    for(int i=0;i<n;i++){
        double l=2*(.24+(left?-1.:1.)*fee(i));
        double a=.32+2*l-K, b=1.7;
        double c=.4*(4*l-K)-1.3*K, d=1.17+4*l-K;
        sum-=2*u[i]*K*(b*c-a*d)/(c*c+.5*c*d+K*d*d);
    }
    return sum;
}

double run(bool left,double e,double h,bool reverse=false,bool drift=false){
    // All velocities vanish unless the optional invisible drift is added.
    State s{};
    double mu=(sqrt(5.)-1)/2;
    Row u={0,1,mu,-mu,-1}, rates={.1,-.2,.03,.37,-.12};
    for(int i=0;i<n;i++){
        s[n+i]=(reverse?-1:1)*e*u[i];
        s[2*n+i]=(left?pi/2:0)+e;
        if(drift){
            s[k+i]=rates[i];
            s[k+n+i]=-rates[i]-rates[nexti(i)];
        }
    }
    double E=Eval(s).energy, err=0., imp=0.;
    auto impulseRate=[](const State& z){
        double r=0;
        for(int i=0;i<n;i++)r-=.5*pow(sin(2*z[2*n+i]),2)*(port(z,i,k)-z[2*k-1]);
        return r;
    };
    for(int j=0;j<int(round(180/h));j++){
        double r=impulseRate(s);
        step(s,h);
        if(connected)imp+=h*(r+impulseRate(s))/2;
        if(j%100==0){
            Eval b(s);
            err=max(err,abs(b.energy+s[2*k]-E));
            assert(abs(b.omega+s[2*k-1])<1e-11);
        }
    }
    Eval b(s);
    assert(err<1e-8 && abs(b.omega+s[2*k-1])<1e-11);
    assert(abs(b.omega-imp)<1e-8);
    assert(abs(b.m-(left?1:0))<1e-11 && abs(b.avg)>1-1e-10);
    for(double v:b.v)assert(abs(v-b.omega)<1e-9);
    if(!drift)assert(abs(b.energy-(left?.26:.2)-b.omega*b.omega/5)<1e-10);
    if(!reverse && !drift)
        cout<<(flat?"flat costs  ":(!connected?"disconnected  ":"normal  "))<<(left?"left":"right")<<"  eps="<<e<<"  h="<<h<<"  rate="<<b.omega
            <<"  rate/eps^3="<<b.omega/(e*e*e)<<"  ledger err="<<err<<"\n";
    return b.omega;
}

void returns(double h){
    // Count full turns of an actual tip relative to the reaction rotor,
    // after transients, checking subsequent periods against the late rate.
    State s{};
    double mu=(sqrt(5.)-1)/2;
    Row u={0,1,mu,-mu,-1};
    for(int i=0;i<n;i++){
        s[n+i]=.1*u[i];
        s[2*n+i]=.1;
    }
    for(int j=0;j<int(round(200/h));j++)step(s,h);
    const auto b=Eval(s);
    double T=pi/abs(b.omega);
    assert(T>10000 && T<20000);
    double phase=port(s,0)-s[k-1];
    double target=2*pi*(1+floor(phase/(2*pi)));
    double last=0,err=0;
    int count=0;
    for(int j=0;j<int(4*T/h) && count<3;j++){
        step(s,h);
        double after=port(s,0)-s[k-1];
        if(after>=target){
            double t=(j+(target-phase)/(after-phase))*h;
            if(count)err=max(err,abs((t-last)/T-1));
            last=t;
            target+=2*pi;
            count++;
        }
        phase=after;
    }
    cout<<"Crossings "<<count<<"  step "<<h<<"  predicted period "<<T
        <<"  max relative period error "<<err<<"\n";
    assert(count==3 && err<1e-6);
}

int main(){
    cout<<setprecision(10);
    for(bool left:{false,true}){
        double target=coefficient(left);
        cout<<"Predicted coefficient "<<target<<"\n";
        double prev=10;
        for(double e:{.1,.05,.025,.0125,.00625}){
            double v=run(left,e,.01);
            double err=abs(v/(e*e*e)-target);
            assert(err<prev && v*target>0);
            prev=err;
        }
        assert(prev<.0002);
        double v=run(left,.05,.005);
        assert(abs(run(left,.05,.01)-v)<1e-10);
        assert(abs(run(left,.05,.01,true)+v)<1e-10);
        assert(abs(run(left,.05,.01,false,true)-v)<1e-10);
        flat=true;
        assert(abs(run(left,.05,.01))<1e-12);
        flat=false;
        connected=false;
        assert(abs(run(left,.05,.01))<1e-12);
        connected=true;
    }
    returns(.05);
    returns(.025);
    cout<<"All rate, reflection, null-motion, control and energy checks passed.\n";
}
