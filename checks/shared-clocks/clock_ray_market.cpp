// C++17. Integrate the 10 physical rotors and 5 selectors after eliminating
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
constexpr int n=5, k=3*n;
using State=array<double,2*k+1>;
using Row=array<double,n>;
bool flat=false;
double fee(int i){return flat?.06:.04+.01*i;}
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
    Eval(const State& s,bool clamp){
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
        if(!clamp){
            x=((1.75-m)*left+.25*right)/det;
            y=((.75+m)*right+.25*left)/det;
        }
        energy=.25*(norm(x)+norm(y))+.125*norm(x-y);
        for(int i=0;i<n;i++){
            energy+=(w[i]*fee(i)+
                .5*(w[i]*norm(u[i]-x)+(1-w[i])*norm(u[i]-y)))/n;
        }
        for(int i=k;i<2*k;i++)energy+=s[i]*s[i]/(2*n);
    }
};
State rhs(const State& s,bool clamp){
    Eval b(s,clamp);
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
void step(State& s,double h,bool clamp){
    auto a=rhs(s,clamp), b=rhs(add(s,a,h/2),clamp);
    auto c=rhs(add(s,b,h/2),clamp), d=rhs(add(s,c,h),clamp);
    for(int j=0;j<=2*k;j++)s[j]+=h*(a[j]+2*b[j]+2*c[j]+d[j])/6;
}
State initial(Row w,Row phases){
    State s{};
    Row drift={.19,-.08,.018,.41,-.29};
    for(int i=0;i<n;i++){
        s[i]=.37*(i+1);
        s[n+i]=phases[i]-.37*(i+1)-.37*(nexti(i)+1);
        s[2*n+i]=asin(sqrt(w[i]));
        s[k+i]=drift[i];
        s[k+n+i]=1.7-drift[i]-drift[nexti(i)]+.001*(i-2);
    }
    return s;
}
double test(State s,bool clamp=false,double h=.02,bool report=false){
    Eval start(s,clamp);
    double error=0;
    for(int i=0;i<int(round(220/h));i++){
        step(s,h,clamp);
        if(i%100==0){
            Eval now(s,clamp);
            error=max(error,abs(now.energy+s[2*k]-start.energy));
            assert(abs(now.omega-start.omega)<1e-10);
        }
    }
    Eval end(s,clamp);
    double sep=10;
    for(int i=k;i<k+2*n;i++)for(int j=k;j<i;j++)
        sep=min(sep,abs(s[i]-s[j]));
    if(report)cout<<"m "<<start.m<<" -> "<<end.m<<"  coherence "<<abs(start.avg)
        <<" -> "<<abs(end.avg)<<"  rate "<<end.omega<<"  min speed gap "<<sep
        <<"  ledger error "<<error<<"\n";
    assert(error<1e-6 && sep>1e-4);
    if(!clamp)assert(abs(end.avg)>1-1e-7);
    return end.m;
}
int main(){
    cout<<setprecision(9);
    Row phases={-.012,.006,.013,-.008,.001};
    Row w={.999,.999,.999,.999,.004};
    auto a=initial(w,phases);
    assert(test(a,false,.02,true)>.99999);
    assert(test(a,true,.02,true)<1e-6);
    for(auto& v:w)v=1-v;
    assert(test(initial(w,phases),false,.02,true)<1e-6);
    auto split=initial({1,1,1,1,0},phases);
    assert(abs(test(split,false,.02,true)-.8)<1e-10);
    split[2*n+4]=.0001;
    assert(test(split,false,.02,true)>.99999);
    // Hold all allocations and velocities fixed, changing only port phases.
    Row diverse={.12,1.39,2.68,-2.29,-1.06};
    int flips=0;
    for(int j=51;j<=95;j++){
        w.fill(j/100.);
        auto left=initial(w,phases), other=initial(w,diverse);
        double l=test(left), r=test(other);
        if(l>.99999 && r<.00001){
            if(!flips++){
                assert(test(left,false,.01,true)>.99999);
                assert(test(other,false,.01,true)<1e-5);
            }
        }
    }
    assert(flips>0);
    cout<<"Contrasting allocations on "<<flips<<" of 45 grid points\n";
    // Each competitor has exactly the same costs and speeds in the two
    // preparations. Permute just the angles with equal initial selectors.
    {
        w.fill(.727);
        Row alpha={.07,.27,-.14,2.16,-.39};
        Row beta={-.39,2.16,-.14,.27,.07};
        auto p=initial(w,alpha), q=initial(w,beta);
        for(int i=0;i<n;i++){
            p[k+n+i]=q[k+n+i]=1.7-p[k+i]-p[k+nexti(i)];
        }
        Eval a0(p,false), b0(q,false);
        for(int i=0;i<n;i++)assert(abs(a0.v[i]-1.7)+abs(b0.v[i]-1.7)<1e-12);
        assert(abs(a0.energy-b0.energy)<1e-12);
        assert(abs(a0.x-b0.x)+abs(a0.y-b0.y)<1e-12);
        cout<<"Reflected preparation, same energy "<<a0.energy<<"\n";
        for(double h:{.02,.01,.005}){
            assert(test(p,false,h,true)<1e-6);
            assert(test(q,false,h,true)>1-1e-6);
        }
        flat=true;
        double a=test(p),b=test(q);
        cout<<"Equal fees: "<<a<<" and "<<b<<"\n";
        assert(abs(a-b)<1e-7);
    }
}
