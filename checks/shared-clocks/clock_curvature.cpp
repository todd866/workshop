// CLOCK_CURVATURE.md. Independent evolution from a flat preparation.
// g++ -std=c++17 -O3 -Wall -Wextra -Werror clock_curvature.cpp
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

struct History {
    bool pulse;
    double amp;
    double q(double t) const {
        // a=exp(amp*t^6), or exp(amp*[4t(1-t)]^6) on [0,1].
        double u=pulse?4*t*(1-t):t, du=pulse?4-8*t:1, ddu=pulse?-8:0;
        double h=amp*6*std::pow(u,5)*du;
        return amp*(30*std::pow(u,4)*du*du+6*std::pow(u,5)*ddu)+h*h;
    }
};

void evaluate(History a, int steps, int res) {
    std::vector<std::array<double,2>> slabs;
    const double h=1./steps, r=1/std::sqrt(3.);
    for(int j=0;j<steps;++j) {
        // Fourth-order commutator-free pair, two Gauss nodes.
        double l=a.q(h*(j+.5-.5*r)),u=a.q(h*(j+.5+.5*r));
        slabs.push_back({(.5+r)*l+(.5-r)*u,(.5-r)*l+(.5+r)*u});
    }
    double action=0;
    for(int i=0;i<=10000;++i) {
        double q=a.q(i/10000.);
        action+=q*q*((i==0 || i==10000)?1:2+2*(i%2))/30000.;
    }
    std::array<double,2> i2{},i3{},forward{};
    double hubble=0, wr=0, persistence=0;
    const int cap=256;
    for(int j=0;j<=cap*res;++j) {
        const double k=double(j)/res;
        State v{1.,Z(0.,-k)};
        for(auto s:slabs) {
            advance(v,k,s[0],h/2);
            advance(v,k,s[1],h/2);
        }
        wr=std::max(wr,std::abs(std::imag(std::conj(v.f)*v.g)+k)/(1+k));
        const double wt=(j==0 || j==cap*res?1:2+2*(j%2))/(3.*res);
        hubble+=wt*(1-1/std::norm(v.f));
        if(a.pulse && k>0) {
            // The free outgoing oscillator has n=|v+v'/(ik)|^2/4.
            double n=std::norm(v.f+v.g/Z(0,k))/4;
            persistence+=wt*k*k*std::log1p(n);
        }
        for(int m=0;m<2;++m) {
            if(m==1) advance(v,k,0.,.75);
            double p=std::norm(v.f),z=1/p-1;
            double G=z-std::log1p(z);
            i3[m]+=wt*k*k*G;
            i2[m]+=wt*k*G;
            forward[m]+=wt*k*k*(p-1-std::log(p));
        }
    }
    double h0=a.pulse?0:6*a.amp;
    // Leading cutoff tails for smooth active endpoint q(1).
    double q=a.q(1.);
    double corrected=(i3[0]+q*q/(8*cap))*8/pi;
    double hubbleCorr=(hubble+q/(2*cap))*2/pi;
    std::cout<<(a.pulse?"return":"active")<<" "<<a.amp<<" "<<steps<<" "<<res
             <<" "<<action<<" "<<8*i3[0]/pi<<" "<<corrected<<" "<<h0<<" "<<hubbleCorr<<" "<<wr<<"\n";
    if(a.pulse) {
        std::cout<<"  before/after .75 flat: D3 "<<8*i3[0]/pi<<" "<<8*i3[1]/pi
                 <<" D2 "<<i2[0]<<" "<<i2[1]<<" forwardD3 "<<8*forward[0]/pi
                 <<" "<<8*forward[1]/pi<<" persistence "<<8*persistence/pi<<"\n";
        if(steps>=600) {
            assert(std::abs(i3[0]-i3[1])<.0001*i3[0]);
            assert(i2[1]>i2[0]);
            assert(std::abs(8*persistence/pi-action)<1e-6*action);
            assert(std::abs(forward[0]-forward[1])>1e-6);
        }
    }
    if(steps>=600) {
        assert(wr<1e-9);
        assert(std::abs(hubbleCorr-h0)<.001);
        assert(std::abs(corrected-action)<.0001*action);
    }
}
int main() {
    std::cout<<std::setprecision(10)<<std::unitbuf;
    std::cout<<"shape amp slabs samples_per_k action D3_raw D3_tail H H_tail max_Wronskian_error\n";
    for(auto a:{History{false,.6},History{false,-.4},History{true,.4},History{true,-.68}})
        for(int n:{320,640,1280}) evaluate(a,n,n/20);
}
