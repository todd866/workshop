// CLOCK_RADIATION.md. t is conformal, pulse ends at t=1.
// g++ -O3 -std=c++17 -Wall -Wextra -Werror clock_radiation.cpp
#include <cassert>
#include <cmath>
#include <complex>
#include <iostream>
#include <iomanip>
#include <vector>
#include <array>
using Z = std::complex<double>;
const double pi = std::acos(-1.);
struct State { Z f,g; };

// Advance (v,v') under a constant effective potential for one slab.
void advance(State& v, double k, double q, double h) {
    const double d=q-k*k,z=std::sqrt(std::abs(d)),theta=z*h;
    double c=d>0?std::cosh(theta):std::cos(theta);
    double s=z==0?h:(d>0?std::sinh(theta):std::sin(theta))/z;
    v={c*v.f+s*v.g,d*s*v.f+c*v.g};
}


double weight(int j, int N, double step) {
    return step*(j==0 || j==N?1:2+2*(j%2))/3;
}

// Integrate the symmetric beta(9,9) density twice to interpolate
// between a=1 and a=1+A(t-1/2), then add a compact bump.
double binomial(int n,int k) {
    double v=1;
    for(int m=1;m<=k;++m) v*=(n-m+1.)/m;
    return v;
}
double beta_cdf(double t,int a,int b) {
    int n=a+b-1;
    double v=0;
    for(int j=a;j<=n;++j)
        v+=binomial(n,j)*std::pow(t,j)*std::pow(1-t,n-j);
    return v;
}
struct History {
    double A, bump;
    double b() const { return 1/A-.5; }
    double q(double t) const {
        double z=4*t*(1-t);
        double a=1+A*(t*beta_cdf(t,9,9)-.5*beta_cdf(t,10,9))+bump*std::pow(z,10);
        double dd=A*9*binomial(17,8)*std::pow(t*(1-t),8)
          + bump*(90*std::pow(z,8)*(4-8*t)*(4-8*t)-80*std::pow(z,9));
        assert(a>0);
        return dd/a;
    }
};
struct Evolution {
    std::vector<double> slab;
    double dt;
    Evolution(History a, int N) : dt(.5/N) {
        const double r=1/std::sqrt(3.);
        for(int j=0;j<N;++j) {
            double l=a.q((j+.5-.5*r)/N), u=a.q((j+.5+.5*r)/N);
            for(double c: {.5+r,.5-r}) slab.push_back(c*l+(1-c)*u);
        }
    }
    State mode(double k) const {
        State v{1.,Z(0,-k)};
        for(double q:slab) advance(v,k,q,dt);
        return v;
    }
    // Return exp(-2κ) d(-iκ) using two real initial conditions.
    double laplace(double k) const {
        double x=1,y=-k,z=1,w=k;
        for(double q:slab) {
            double d=q+k*k,r=std::sqrt(std::abs(d)),a=r*dt;
            double c=d>0?std::cosh(a):std::cos(a);
            double s=r==0?dt:(d>0?std::sinh(a):std::sin(a))/r;
            double X=c*x+s*y, Zed=c*z+s*w;
            y=d*s*x+c*y; w=d*s*z+c*w;
            x=X; z=Zed;
        }
        return -.25*(k*x-y)*(k*z-w);
    }
};

// Independent imaginary-axis W', W'' and increment W(t2)-W(t).
struct Lap { double wp=0,wpp=0,diff=0; };
Lap integrate(const Evolution &ev,double t,double t2) {
    Lap r;
    const int N=640;
    double step=24/((t-1)*N);
    for(int j=0;j<=N;++j) {
        double k=step*j;
        double w=weight(j,N,step)*ev.laplace(k)*std::exp(-2*k*(t-1))/(2*pi*pi);
        r.wp-=2*w;
        r.wpp+=4*k*w;
        r.diff+=w*(j==0?-2*(t2-t):std::expm1(-2*k*(t2-t))/k);
    }
    return r;
}

// Evaluate four correlation differences with an arbitrary offset and
// unknown amounts of the two affine changes to the metric response.
// Each column is a lens integral at the same receiver depth.
using Four=std::array<long double,4>;
struct Receivers {
    int N;
    std::vector<long double> slopes;
    explicit Receivers(int steps) : N(steps), slopes(2*steps+1) { }
    void addMode(State v, double k, double wt, double n, History a) {
        for(int j=0;j<=2*N;++j) {
            double t=2.5+double(j)/(2*N), u=t+a.b();
            State r=v;
            advance(r,k,0.,t-1);
            double energy=.25*k*(std::norm(r.g-r.f/u)-k*k-1/(u*u)
                                   +k*k*(std::norm(r.f)-1));
            slopes[j]+=wt*(energy-k*k*k*n)/(2*a.A);
        }
    }
    // Sum absolute weights = 1. Three columns are annihilated.
    long double contrast(History a) const {
        std::vector<long double> f(N+1);
        for(int j=0;j<N;++j)
            f[j+1]=f[j]+(slopes[2*j]+4*slopes[2*j+1]+slopes[2*j+2])/(6*N);
        Four v{},g{},z{},cof{};
        int tenth[4]={1,3,5,8};
        for(int m=0;m<4;++m) {
            int start=tenth[m]*N/10;
            assert((N-start)%2==0);
            long double L=tenth[m]/5.L;
            for(int j=start;j<=N;++j) {
                long double r=(long double)j/N, u=3.5L+a.b()-r;
                long double lens=pi*(4*r*r*r/3-L*r*r+L*L*L/12);
                long double w=lens*weight(j-start,N-start,1./N)*std::pow(a.A*u,3);
                v[m]+=w; g[m]+=w*u; z[m]+=w*4*f[N-j];
            }
        }
        long double total=0, signal=0, e=0, r=0, s=0;
        for(int i=0;i<4;++i) {
            int j=(i+1)%4,k=(i+2)%4,l=(i+3)%4;
            cof[i]=(i%2?-1:1)*((v[k]-v[j])*(g[l]-g[j])-(v[l]-v[j])*(g[k]-g[j]));
            total+=std::abs(cof[i]);
        }
        assert(total>0);
        std::cout<<"  weights";
        for(int i=0;i<4;++i) {
            auto w=cof[i]/total;
            e+=w; r+=w*v[i]; s+=w*g[i]; signal+=w*z[i];
            std::cout<<" "<<w;
        }
        assert(std::abs(e)+std::abs(r)+std::abs(s)<1.e-12);
        std::cout<<" contrast "<<signal<<"\n";
        return signal;
    }
};
struct Data { double D,E,W,ratio; long double signal; };
Data run(History a, int steps, int res, int K) {
    Evolution ev(a,steps);
    Receivers receivers(steps/4);
    const double t=2.75, u=t+a.b(), h=1/u;
    double action=0, D=0,E=0,W=0,Wp=0,Wpp=0,energy=0,pressure=0;
    for(int j=0;j<=4000;++j) {
        double q=a.q(j/4000.);
        action+=weight(j,4000,.00025)*q*q;
    }
    // The Einstein response is first order, with κ=1 and a deliberately
    // nonzero constant extra radiation term. Evaluate e on both sides.
    double du=.001, em=0, ep=0;
    auto zero=ev.mode(0);
    assert(std::abs(zero.f-(1+.5*a.A))<1.e-8 && std::abs(zero.g-a.A)<1.e-8);
    assert(std::abs(ev.laplace(0)+.25*a.A*a.A)<1.e-8);
    for(int j=1;j<=K*res;++j) {
        double k=double(j)/res, wt=weight(j,K*res,1./res)/(2*pi*pi);
        State v=ev.mode(k);
        double n=std::norm(v.f+v.g/Z(0,k))/4;
        if(a.A==1.25) receivers.addMode(v,k,wt,n,a);
        E+=wt*k*k*k*n;
        D+=wt*.5*k*k*std::log1p(n);
        auto scaled=[&](double age){
            State r=v;
            advance(r,k,0.,age-a.b()-1);
            return wt*k*(std::norm(r.g-r.f/age)-k*k-1/(age*age)
                         +k*k*(std::norm(r.f)-1))/4;
        };
        em+=scaled(u-du); ep+=scaled(u+du);
        advance(v,k,0.,t-1);
        double amp=std::norm(v.f), v2=std::norm(v.g);
        W+=wt*k*(amp-1)/2;
        Wp+=wt*k*std::real(std::conj(v.f)*v.g);
        Wpp+=wt*k*(v2-k*k*amp);
        // Direct minimal stress, with the same radiation vacuum subtracted.
        double kin=std::norm(v.g-h*v.f)-k*k-h*h, grad=k*k*(amp-1);
        energy+=wt*k*(kin+grad)/4;
        pressure+=wt*k*(kin-grad/3)/4;
    }
    auto vacuum=[](double x){return 1./(960*pi*pi*std::pow(x,4));};
    auto slope=[&](double e,double x){return (e+vacuum(x)+.17)/(2*a.A);};
    double dd=(slope(ep,u+du)-slope(em,u-du))/(2*du);
    double geom=6*dd/std::pow(a.A*u,3);
    double source=3*(energy-3*pressure-4*vacuum(u))/std::pow(a.A*u,4);
    std::cout<<"Linear response trace "<<geom<<" source "<<source<<"\n";
    assert(std::abs(geom-source)<1.e-8 && std::abs(geom/source-1)<.0005);
    double L=.5*(W*h*h-Wp*h);
    auto lap=integrate(ev,t,t+u);
    std::cout<<"A "<<a.A<<" bump "<<a.bump<<" steps "<<steps<<" dk 1/"<<res<<" K "<<K
             <<"\n  D "<<D<<" curvature "<<action/(32*pi)<<" E "<<E
             <<"\n  e-E "<<energy-E<<" p_scaled-E/3 "<<pressure-E/3
             <<" W' "<<Wp<<" rotated "<<lap.wp
             <<" W'' "<<Wpp<<" rotated "<<lap.wpp<<"\n";
    assert(std::abs(D-action/(32*pi))<2.e-6);
    assert(std::abs(energy-E-L)<1.e-7 && std::abs(pressure-E/3-Wpp/6-L)<1.e-7);
    assert(std::abs(Wp-lap.wp)<5.e-6 && std::abs(Wpp-lap.wpp)<6.e-6);
    const double expected=a.A*a.A/(16*pi*pi);
    double ratio=0;
    for(double age: {8.,128.,4096.}) {
        double x=age-a.b(),y=2*age-a.b();
        auto one=integrate(ev,x,y), two=integrate(ev,y,y);
        double rise=(one.diff+age*(one.wp-2*two.wp))/2;
        ratio=rise/std::log(2.)/expected;
        std::cout<<"  u "<<age<<" slope "<<rise/std::log(2.)<<" predicted "
                 <<expected<<" ratio "<<ratio<<"\n";
    }
    assert(std::abs(ratio-1)<.004);
    return {D,E,W,ratio,a.A==1.25?receivers.contrast(a):0};
}
int main() {
    std::cout<<std::setprecision(11);
    long double base=0, fine=0;
    for(History a: {History{1.25,0},History{1.25,.08},History{2.,0}}) {
        auto x=run(a,480,128,96), y=run(a,960,256,128);
        assert(std::abs(x.D-y.D)<2.e-6 && std::abs(x.E-y.E)<2.e-6);
        assert(std::abs(x.W-y.W)<2.e-6 && std::abs(x.ratio-y.ratio)<2.e-6);
        if(a.A==1.25 && a.bump==0) { base=x.signal; fine=y.signal; }
        if(a.A==1.25 && a.bump>0) {
            std::cout<<"  pair contrast coarse "<<base-x.signal<<" fine "<<fine-y.signal<<"\n";
            assert(std::abs(fine-y.signal)>1.e-13 && std::abs((base-x.signal)/(fine-y.signal)-1)<.001);
        }
    }
    std::cout<<"All checks passed.\n";
}
