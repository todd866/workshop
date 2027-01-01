// CLOCK_QUANTUM_RATE.md. C++17, POSIX long-double Bessel functions.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <complex>
#include <iomanip>
#include <iostream>
using R=long double;
using Z=std::complex<R>;
const R pi=acosl(-1.L);
const Z I(0,1);

struct Mode {
    R n;
    Z c, s;
    explicit Mode(int k):n(k) {
        Z f=1/sqrtl(2*n), v=(-I*n-.5L)*f;
        c=pi/2*(-n*y1l(n)*f-y0l(n)*v);
        s=pi/2*( n*j1l(n)*f+j0l(n)*v);
    }
    struct Pair { Z f,d; };
    Pair at(R t) const {
        Z f=sqrtl(t)*(c*j0l(n*t)+s*y0l(n*t));
        Z d=-sqrtl(t)*n*(c*j1l(n*t)+s*y1l(n*t));
        return {f,d};
    }
    Z pair(R t) const {
        auto [f,d]=at(t);
        return d*d+n*n*f*f;
    }
    // Primitive of the pair coefficient, and of the diagonal term.
    std::pair<Z,R> primitive(R t) const {
        auto [f,d]=at(t);
        return {t*(d*d+n*n*f*f)+f*d,t*(norm(d)+n*n*norm(f))+real(f*conj(d))};
    }
};

void check() {
    R e=0, p=0, wr=0;
    for(int k:{1,2,7,21,40,99}) {
        Mode m(k);
        e=std::max(e,abs(m.pair(1)-(I/2.L+1.L/(8*k))));
        R a=1.25L,h=.125L;
        int cells=4096;
        Z sum=0;
        for(int j=0;j<=cells;++j) {
            R t=a+j*h/cells;
            auto [f,d]=m.at(t);
            wr=std::max(wr,fabsl(imag(conj(f)*d)+.5L));
            sum+=m.pair(t)*((j==0||j==cells)?1.L:((j%2)?4.L:2.L));
        }
        p=std::max(p,abs(m.primitive(a+h).first-m.primitive(a).first-
                         sum*h/(3.L*cells)));
    }
    std::cout<<"max initial pair, Wronskian, Simpson gaps: "<<e<<" "<<wr<<" "<<p<<"\n";
    assert(e<1e-10L && wr<1e-10L && p<1e-9L);
}

void windows(R a, int inverse) {
    const int fields=2;
    const R h=1.L/inverse;
    R v1=0,v2=0,shift=0,logp=0,bulk=0;
    Z cross=0;
    for(int j=1;j<=128*inverse;++j) {
        Mode m(j);
        auto [z0,a0]=m.primitive(a);
        auto [z1,a1]=m.primitive(a+h);
        auto [z2,a2]=m.primitive(a+2*h);
        (void)a2;
        Z l=z1-z0, r=z2-z1;
        R A=(a1-a0)/h, B2=norm(l/h);
        R freq=sqrtl(A*A-B2);
        assert(freq>=j-1e-7L);
        v1+=norm(l); v2+=norm(r); cross+=l*conj(r);
        shift+=B2/(A+freq);
        logp+=log1pl(-B2/((A+freq)*(A+freq)));
        // A different clock, adding the total derivative of w^2/(2t).
        Z f0=m.at(a).f, f1=m.at(a+h).f;
        bulk+=norm(l+f1*f1/(2*(a+h))-f0*f0/(2*a));
        if(j==32*inverse || j==128*inverse) {
            R scale=8*a*a/(pi*h);
            Z corr=cross/sqrtl(v1*v2);
            std::cout<<inverse<<" "<<j<<" "<<v1*scale<<" "<<real(corr)<<" "<<imag(corr)
                     <<" "<<shift*8*a*a-logl(1/h)<<" "<<expl(fields*logp)
                     <<" "<<bulk*scale<<"\n";
            if(inverse==2048 && j==128*inverse) {
                assert(fabsl(v1*scale-1)<.01L);
                assert(fabsl(real(corr))<.01L);
                assert(fabsl(imag(corr)-2*logl(2)/pi)<.01L);
                assert(bulk*scale<.01L);
            }
        }
    }
}

// Velocity profiles from clock_pulses.cpp, as unit-strength real functions.
// Only the even Fourier modes of the first and odd of the second survive.
Z velocity(int i,int n) {
    const int size=4096;
    R width=i?.69L:.66L, centre=i?1.52L:0;
    if(n%2!=i) return 0.L;
    // Integration by parts on one bump. The second image doubles its coefficient.
    R f=0;
    for(int j=0;j<size;++j) {
        R u=2.L*(j+.5L)/size-1;
        f+=powl(1-u*u,8)*cosl(n*width*u);
    }
    return I*R(n)*std::polar(1.L,-n*centre)*(2*width/(pi*size)*f);
}
constexpr int cut=256;
using Waves=std::array<Z,cut+1>;
Z signed_at(const Waves& v,int k) { return k<0 ? conj(v[-k]) : v[k]; }
Z product(const Waves& x,const Waves& y,int q,int size) {
    Z ans=0;
    for(int k=-size;k<=size;++k) {
        if(std::abs(q-k)<=size) ans+=signed_at(x,k)*signed_at(y,q-k);
    }
    return ans;
}
void signal() {
    Waves data[2]={};
    for(int n=1;n<=cut;++n) data[n%2][n]=velocity(n%2,n);
    std::cout<<"t abs(h1) abs(h3) forbidden_even max_half_cutoff_change\n";
    for(R t:{1.L,1.05L,1.2L,2.L,4.L,10.L,100.L}) {
        Waves plus[2]={},minus[2]={};
        for(int n=1;n<=cut;++n) {
            R f=pi/2*(j0l(n)*y0l(t*n)-y0l(n)*j0l(t*n));
            R p=pi*n/2*(y0l(n)*j1l(t*n)-j0l(n)*y1l(t*n));
            plus[n%2][n]=sqrtl(t)*(p+I*R(n)*f)*data[n%2][n];
            minus[n%2][n]=sqrtl(t)*(p-I*R(n)*f)*data[n%2][n];
        }
        auto h=[&](int q, int N) {
            return product(plus[0],plus[1],q,N)-product(minus[0],minus[1],q,N);
        };
        R gap=std::max(abs(h(1,cut)-h(1,cut/2)),abs(h(3,cut)-h(3,cut/2)));
        assert(abs(h(2,cut))<1e-15L && gap<1e-8L);
        if(t==10) assert(abs(h(1,cut))>1e-5L);
        if(t<=1.05L) assert(abs(h(1,cut))<1e-8L);
        std::cout<<t<<" "<<abs(h(1,cut))<<" "<<abs(h(3,cut))<<" "
                 <<abs(h(2,cut))<<" "<<gap<<"\n";
    }
}

// Variance of a sharp spatial derivative mode, in contrast with C_t.
// Sum the pair coefficient over ordered signed indices n+m=1.
void sharp() {
    R phase=0,rate=0;
    auto prev=Mode(1).at(1);
    std::cout<<"N norm2_F1_vac norm2_R1_vac_div_N\n";
    for(int n=2;n<=131072;++n) {
        auto p=Mode(n).at(1);
        R m=1-n;
        Z x=I*(m*p.d*prev.f+R(n)*p.f*prev.d)/(2*pi);
        Z y=(p.d*prev.d-R(n)*m*p.f*prev.f)/(2*pi);
        phase+=8*norm(x); rate+=8*norm(y); // signs of ordering, Wick pairings, 2 species
        prev=p;
        if(n==128 || n==4096 || n==131072)
            std::cout<<n<<" "<<phase<<" "<<rate/n<<"\n";
    }
    assert(fabsl(phase-1/(8*pi*pi))<1e-6L && fabsl(rate/131072-1/(2*pi*pi))<1e-5L);
}

int main() {
    std::cout<<std::setprecision(10);
    check();
    signal(); sharp();
    std::cout<<"1/h N variance_ratio Re_overlap Im_overlap offset_residual ground_weight bulk_ratio\n";
    for(int inv:{8,32,128,512,2048}) windows(1,inv);
    std::cout<<"limits variance_ratio=1 Re=0 Im="<<2*logl(2)/pi
             <<" ground="<<powl((pi/4)/sinhl(pi/4),2)<<" bulk=0\n";
}
