// Numerical checks for CLOCK_PULSES.md. C++17 with POSIX Bessel functions.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <complex>
#include <iomanip>
#include <iostream>
#include <vector>
using Z=std::complex<double>;
using Vec=std::vector<Z>;
using Row=std::vector<double>;
using Two=std::array<double,2>;
constexpr double pi=3.14159265358979323846;
constexpr Z I(0,1);

// f_i is a pair of compact bumps. g_i=f'_i. An odd packet changes sign after pi.
double g(int i,double z) {
    double w=i?.69:.66, u=z-(i?1.52:0);
    int n=int(std::round(u/pi));
    double x=(u-n*pi)/w;
    if(std::abs(x)>=1) return 0;
    return ((i && n%2)?-1.:1.)*(-16*x/w)*std::pow(1-x*x,7);
}

Vec spectrum(int i,int modes) {
    const int n=8192;
    Vec a(modes+1);
    for(int s=0;s<n;++s) {
        double u=2*pi*s/n;
        Z z=std::polar(1.,-u), p=1.;
        double x=g(i,u)/n;
        for(auto& b:a) { b+=x*p; p*=z; }
        assert(g(0,u)*g(1,u)==0);
    }
    for(int k=0;k<=modes;++k) {
        if(!k || (k%2)!=i) { assert(std::abs(a[k])<1e-13); a[k]=0; }
    }
    return a;
}

// Null response sqrt(t)*(Y_t+sign*Y_z), a=1, via independent Bessel modes.
Vec wave(const Vec& a,double t,int sign) {
    Vec b(a.size());
    for(int k=1;k<int(a.size());++k) {
        double f=pi/2*(::j0(k)*::y0(k*t)-::y0(k)*::j0(k*t));
        double v=pi*k/2*(::y0(k)*::j1(k*t)-::j0(k)*::y1(k*t));
        b[k]=sqrt(t)*a[k]*(v+I*double(sign*k)*f);
    }
    return b;
}
double at(const Vec& a,double z) {
    Z w=std::polar(1.,z), s=0;
    for(int k=int(a.size())-1;k>=1;--k) s=(s+a[k])*w;
    return 2*s.real();
}

// Euler average of the integral kernel. Composite midpoint quadrature.
double kernel(int i,double t,double z,int sign,int n) {
    double T=t-1, u=z+sign*T, h=2*T/n, x=g(i,u);
    constexpr int m=48;
    for(int l=0;l<n;++l) {
        double r=h*(l+.5), vel=g(i,u-sign*r), sum=0;
        if(vel==0) continue;
        for(int j=0;j<m;++j) {
            double b=.25*(1+cos(pi*(j+.5)/m));
            double D=1+b*r*(2*T-r)/(2*t);
            sum+=(1+b*(2*T-r))/(D*sqrt(D));
        }
        x-=h*vel*sum/(4*m*t);
    }
    return x;
}

void compare(const Vec& a,const Vec& b) {
    double worst=0;
    int checks=0;
    for(int i:{0,1}) for(int sign:{-1,1}) for(double t:{1.15,2.5,6.,14.}) {
        auto h=wave(i?b:a,t,sign);
        for(double z:{.08,.7,1.2,2.25,3.04,4.01,5.54}) {
            worst=std::max(worst,std::abs(at(h,z)-kernel(i,t,z,sign,32768)));
            ++checks;
        }
    }
    std::cout<<"Bessel vs direct kernel: "<<checks<<" checks, max abs gap "<<worst<<"\n";
    assert(worst<1e-6);
}

Row scan(const Vec& a,const Vec& b,int n,double t) {
    Row out(4,1e30);
    double maxzero=0;
    for(int sign:{-1,1}) {
        auto A=wave(a,t,sign), B=wave(b,t,sign);
        auto col=[&](double z) { return at(A,z)+at(B,z); };
        double u=0,prev=col(u);
        Row best(4,1.e30), pos(4,0.);
        bool found=false;
        for(int l=1;l<=n;++l) {
            double z=2*pi*l/n, x=at(A,z), y=at(B,z);
            int k=0;
            for(double c:{0.,.9,.99,.999}) {
                double j=std::pow(x+c*y,2)+(1-c*c)*y*y;
                if(j<best[k]) { best[k]=j; pos[k]=z; }
                ++k;
            }
            if(!found && prev*(x+y)<=0) {
                double d=z;
                for(int r=0;r<60;++r) {
                    double mid=(u+d)/2;
                    if(col(mid)*prev>0) u=mid; else d=mid;
                }
                maxzero=std::max(maxzero,std::abs(col(d)));
                found=true;
            }
            prev=x+y; u=z;
        }
        assert(found);
        int k=0;
        for(double c:{0.,.9,.99,.999}) {
            auto flux=[&](double z) {
                double x=at(A,z), y=at(B,z);
                return std::pow(x+c*y,2)+(1-c*c)*y*y;
            };
            double lo=pos[k]-2*pi/n, hi=pos[k]+2*pi/n;
            for(int l=0;l<60;++l) {
                double u=(2*lo+hi)/3, v=(lo+2*hi)/3;
                if(flux(u)<flux(v)) hi=v; else lo=u;
            }
            out[k]=std::min({out[k],best[k],flux((lo+hi)/2)});
            ++k;
        }
    }
    out.push_back(maxzero);
    return out;
}

// Fourier coefficients of the characteristic function of total momentum.
// Intensities at k and -k are equal. Both signs are included.
Row sectors(const Vec& a,const Vec& b,double A,int n) {
    Row z(4,0.);
    for(int j=0;j<n;++j) {
        double u=2*pi*j/n, exponent=0;
        for(int r=1;r<int(a.size());++r) {
            double w=pi*A*A*(std::norm(a[r])+std::norm(b[r]))/r;
            exponent-=4*w*std::pow(sin(.5*r*u),2);
        }
        for(int m=0;m<4;++m) z[m]+=cos(m*u)*exp(exponent)/n;
    }
    return z;
}

int main() {
    auto a=spectrum(0,384), b=spectrum(1,384);
    std::cout<<std::setprecision(9);
    compare(a,b);
    std::cout<<"t min: c=0 c=.9 c=.99 c=.999    largest root residual at c=1\n";
    Vec a2=a,b2=b;
    a2.resize(193); b2.resize(193);
    double gap=0;
    for(double t:{1.,1.2,3.,10.,100.,10000.}) {
        auto x=scan(a,b,32768,t), y=scan(a2,b2,16384,t);
        std::cout<<t;
        for(int k=0;k<5;++k) {
            std::cout<<" "<<x[k];
            gap=std::max(gap,std::abs(x[k]-y[k]));
        }
        if(t>=10) assert(x[0]>1e-8 && x[4]<1e-9);
        std::cout<<"\n";
    }
    std::cout<<"max change vs half grid and cutoff "<<gap<<"\n";
    std::cout<<"A   Z0    parallel normalized mean   mean square defect    threshold_miss_upper   log10_zero_miss_upper\n";
    for(double A:{1.,3.,10.,30.,100.}) {
        auto z=sectors(a,b,A,16384), h=sectors(a,b,A,8192);
        for(int i=0;i<4;++i) assert(std::abs(h[i]-z[i])<1e-10);
        double k=pi*A*A*std::norm(a[2])/2, l=pi*A*A*std::norm(b[1]);
        double first=z[1]/z[0];
        double defect=(z[2]-2*z[1]+z[0]+(k*z[3]+l*z[0]+2*z[1])/(k*l))/z[0];
        assert(0<first && first<1 && defect>0);
        double logMiss=std::min(0.,(-.5*std::min(k,l)+std::log1p(exp(-.5*std::abs(k-l)))-log(z[0]))/log(10.));
        std::cout<<A<<" "<<z[0]<<" "<<first<<" "<<defect<<" "<<std::min(1.,4*defect)<<" "<<logMiss<<"\n";
    }
}
