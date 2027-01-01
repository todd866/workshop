// CLOCK_RETURN_COST.md. Compare real-mode stress against evolution on the
// imaginary axis. g++ -O3 -std=c++17 -Wall -Wextra -Werror clock_return_cost.cpp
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


// a=exp(A [4t(1-t)]^12) on the unit interval and a=1 elsewhere.
// This finite-smoothness test has eleven matching derivatives at both ends.
struct History {
    double A;
    double H(double t) const { return A*std::pow(4*t*(1-t),12); }
    double h(double t) const { return 12*A*std::pow(4*t*(1-t),11)*(4-8*t); }
    double q(double t) const {
        double u=4*t*(1-t), b=4-8*t;
        return A*(132*std::pow(u,10)*b*b - 96*std::pow(u,11))+h(t)*h(t);
    }
};

double weight(int j, int N, double step) {
    return step*(j==0 || j==N?1:2+2*(j%2))/3;
}

struct Slab { double q, h; };
using Slabs = std::vector<Slab>;
Slabs prepare(History a, int steps) {
    Slabs s;
    for(int j=0;j<steps;++j) {
        const double r=1/std::sqrt(3.), l=(j+.5-.5*r)/steps, u=(j+.5+.5*r)/steps;
        for(double c: {.5+r,.5-r})
            s.push_back({c*a.q(l)+(1-c)*a.q(u),c*a.h(l)+(1-c)*a.h(u)});
    }
    return s;
}

// x'=z x + h y, y'=h x - z y, z=-ik. Evolve z=+-κ side by side.
double rotated(const Slabs& slabs, double t) {
    const double dt=1./slabs.size();
    double value=0;
    const int N=800;
    for(int j=1;j<=N;++j) {
        double w=64.*j/N, k=w/(2*t);
        double x=1,y=0, u=1,v=0;
        for(auto s:slabs) {
            double r=std::hypot(k,s.h), c=std::cosh(r*dt), b=std::sinh(r*dt)/r;
            double X=(c-k*b)*x+b*s.h*y, U=(c+k*b)*u+b*s.h*v;
            y=b*s.h*x+(c+k*b)*y; v=b*s.h*u+(c-k*b)*v;
            x=X; u=U;
        }
        value+=weight(j,N,32./(t*N))*k*k*k*x*v*std::exp(-2*k*(t-1));
    }
    return -value/(3*pi*pi);
}

struct Result { double D,E,B; std::array<double,2> pressure; };
Result run(double A, int steps, int res, int cutoff) {
    History a{A};
    auto s=prepare(a,steps);
    const double dt=1./s.size();
    double action=0, B=0, D=0, E=0, peak=0;
    for(int j=0;j<=10000;++j) {
        double t=j/10000., q=a.q(t), wt=weight(j,10000,.0001);
        action+=wt*q*q;
        B+=wt*std::sinh(2*a.H(t));
    }
    std::array<double,2> times{2.25,3.25}, P{};
    // Identical pulse, then a unit interval with no expansion, repeated.
    std::array<double,4> dsum{}, esum{};
    for(int j=1;j<=cutoff*res;++j) {
        double k=double(j)/res, wt=weight(j,cutoff*res,1./res);
        State v{1.,Z(0.,-k)};
        for(auto slab:s) advance(v,k,slab.q,dt);
        Z b=(v.f+v.g/Z(0,k))/2., alpha=(v.f-v.g/Z(0,k))/2.;
        double n=std::norm(b);
        peak=std::max(n,peak);
        Z x=1,y=0, phase=std::polar(1.,-k);
        for(int m=0;m<4;++m) {
            Z X=alpha*x+std::conj(b)*y, Y=b*x+std::conj(alpha)*y;
            double nm=std::norm(Y);
            dsum[m]+=wt*k*k*std::log1p(nm)/(4*pi*pi);
            esum[m]+=wt*k*k*k*nm/(2*pi*pi);
            x=X*phase; y=Y*std::conj(phase);
        }
        E+=wt*k*k*k*n/(2*pi*pi);
        D+=wt*k*k*std::log1p(n)/(4*pi*pi);
        for(int m=0;m<2;++m) {
            Z c=alpha*std::conj(b)*std::polar(1.,-2*k*(times[m]-1));
            P[m]-=wt*k*k*k*std::real(c)/(3*pi*pi);
        }
    }
    double cap=std::pow(std::sinh(2*std::abs(A)),2);
    double floor=std::pow(36*pi*pi*D,4./3)/(24*pi*pi);
    double capped=floor/std::cbrt(1-std::pow(1+cap,-3));
    assert(peak<=cap && E>=capped && E>=2*pi*D);
    assert(std::abs(D*32*pi/action-1)<1.e-6);
    std::cout<<"A "<<A<<" N "<<steps<<" dk 1/"<<res<<" Kmax "<<cutoff
             <<" D "<<D<<" E "<<E<<" floor "<<floor<<" capped "<<capped
             <<" duration "<<2*pi*D<<" B "<<B<<"\n";
    for(int m=0;m<2;++m) {
        double z=rotated(s,times[m]);
        std::cout<<"  t "<<times[m]<<" p-E/3 "<<P[m]<<" rotated "<<z<<"\n";
        assert(std::abs(P[m]-z)<2.e-6);
    }
    double late=rotated(s,512)*std::pow(512.,5)*4*pi*pi;
    std::cout<<"  4pi^2 t^5 (p-E/3) at t=512 "<<late<<"\n";
    assert(std::abs(late/B-1)<.008);
    for(int m=1;m<4;++m) {
        double ratio=dsum[m]/D, low=floor*std::pow(m+1.,4./3);
        std::cout<<"  pulses "<<m+1<<" D/D1 "<<ratio<<" E "<<esum[m]
                 <<" floor "<<low<<"\n";
        assert(std::abs(ratio-(m+1.))<.0001 && esum[m]>low);
    }
    return {D,E,B,P};
}
// No resets. Keep a unit flat gap between pulses and double the duration.
void stretch(double A,int steps,int res,int cap,Result single) {
    auto s=prepare(History{A},steps);
    std::array<double,4> D{},E{};
    double dt=1./s.size();
    for(int j=1;j<=cap*res;++j) {
        double k=double(j)/res, wt=weight(j,cap*res,1./res);
        Z x=1,y=0,phase=std::polar(1.,-k);
        for(int m=0;m<4;++m) {
            double w=k*(1<<m);
            State v{1.,Z(0.,-w)};
            for(auto slab:s) advance(v,w,slab.q,dt);
            Z b=(v.f+v.g/Z(0,w))/2., a=(v.f-v.g/Z(0,w))/2.;
            Z X=a*x+std::conj(b)*y, Y=b*x+std::conj(a)*y;
            double n=std::norm(Y);
            D[m]+=wt*k*k*std::log1p(n)/(4*pi*pi);
            E[m]+=wt*k*k*k*n/(2*pi*pi);
            x=X*phase; y=Y*std::conj(phase);
        }
    }
    double q=std::exp(2*std::abs(A))/4;
    assert(q<1);
    double bound=single.E/((1-q)*(1-q));
    std::cout<<"Stretch by 2, N "<<steps<<" dk 1/"<<res<<" Kmax "<<cap
             <<" all-exit ceiling "<<bound<<"\n";
    for(int m=0;m<4;++m) {
        double ratio=D[m]/single.D, expected=(1-std::pow(.125,m+1))/.875;
        std::cout<<"  pulses "<<m+1<<" D/D1 "<<ratio<<" E "<<E[m]<<"\n";
        if(std::abs(ratio-expected)>=2.e-6 || E[m]>bound)
            std::cerr<<"inconsistent stretched train "<<steps<<" "<<m+1<<" "<<std::setprecision(12)
                     <<ratio<<" expected "<<expected<<" energy "<<E[m]<<" ceiling "<<bound<<"\n";
        assert(std::abs(ratio-expected)<2.e-6 && E[m]<=bound);
    }
}
int main() {
    std::cout<<std::setprecision(11);
    auto x=run(.4,640,24,120);
    auto y=run(.4,1280,48,160);
    auto z=run(-.4,1280,48,160);
    for(auto d:{x,z}) {
        assert(std::abs(d.E/y.E-1)<1e-6 && std::abs(d.D/y.D-1)<1e-6);
        double sign=d.B*y.B<0?-1:1;
        for(int j=0;j<2;++j) assert(std::abs(d.pressure[j]-sign*y.pressure[j])<3e-6);
    }
    stretch(.4,640,48,100,x);
    stretch(.4,1280,96,120,y);
    std::cout<<"Checks passed.\n";
}
