// Numerical checks for CLOCK_TRAIL.md. C++17, standard library only.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <complex>
#include <iomanip>
#include <iostream>
#include <vector>
using Z = std::complex<double>;
using Row = std::vector<double>;
constexpr double pi = 3.14159265358979323846;
constexpr Z I(0,1);

void fft(std::vector<Z>& a, bool inverse) {
    int n = int(a.size());
    for (int i=1,j=0; i<n; ++i) {
        int bit = n>>1;
        for (; j&bit; bit>>=1) j ^= bit;
        j |= bit;
        if (i<j) std::swap(a[i],a[j]);
    }
    for (int m=1; m<n; m*=2) {
        Z root = std::polar(1., (inverse ? pi : -pi)/m);
        for (int k=0; k<n; k+=2*m) {
            Z w=1.;
            for (int j=0; j<m; ++j) {
                Z x=a[k+j], y=w*a[k+j+m];
                a[k+j]=x+y; a[k+j+m]=x-y;
                w*=root;
            }
        }
    }
    if (inverse) for (auto& x:a) x/=n;
}
// Free momentum fibre of the model. The Fourier coordinate is u=log(p_1).
// All vectors carry the square-root Jacobian. There is no renormalisation
// between pulses. Each integer word names a distinct orthogonal record.
using Vec = std::vector<Z>;
struct Pair { Vec f,v; };
using Tree = std::vector<Pair>;

double norm(const Vec& a) {
    double t=0;
    for (Z z:a) t+=std::norm(z);
    return t;
}
double flux(const Pair& a) {
    double t=0;
    for (size_t i=0;i<a.f.size();++i) t-=2*imag(conj(a.f[i])*a.v[i]);
    return t;
}
double energy(const Pair& a, const Row& H) {
    double t=norm(a.v);
    for (size_t i=0;i<a.f.size();++i) t+=std::norm(a.f[i]*H[i]);
    return t;
}
Row law(const Tree& tree) {
    Row p;
    double total=0;
    for (const auto& a:tree) {
        p.push_back(norm(a.f));
        total+=p.back();
    }
    assert(total>0);
    for (double& x:p) x/=total;
    return p;
}
double tv(const Row& x, const Row& y) {
    assert(x.size()==y.size());
    double d=0;
    for (size_t i=0;i<x.size();++i) d+=std::abs(x[i]-y[i]);
    return d/2;
}
void advance(Pair& a, const Row& H, double dt) {
    for (size_t i=0;i<H.size();++i) {
        double c=cos(dt*H[i]), s=sin(dt*H[i]);
        Z f=a.f[i],v=a.v[i];
        a.f[i]=c*f+s*v/H[i];
        a.v[i]=c*v-s*f*H[i];
    }
}
Pair child(const Pair& a, const Row& K) {
    Pair b=a;
    for (Vec *y:{&b.f,&b.v}) {
        for (size_t i=0;i<K.size();++i) (*y)[i]*=K[i];
        fft(*y,true);
    }
    return b;
}
Row run(int n, double c, bool verbose) {
    const double L=6;
    Vec f(n);
    Row H(n);
    for (int i=0;i<n;++i) {
        double u=L*(double(i)/n-.5);
        f[i]=exp(-u*u/.12);
        H[i]=hypot(1.,exp(u));
    }
    double scale=sqrt(norm(f));
    for (auto& x:f) x/=scale;
    Tree state={{f,Vec(n)}};
    double old=0,firstFlux=0;
    if (verbose) std::cout<<"k t last_flip all_equal prefix_tv energy_ratio plus_first_flux\n";
    for (int k=0;k<5;++k) {
        double t=std::ldexp(5.,2*k), eta=std::ldexp(c,-k);
        Row pre=law(state);
        double e0=0,e1=0;
        Row kp(n),km(n);
        for (int i=0;i<n;++i) {
            double x=-2*pi*eta*(i<n/2?i:i-n)/L;
            double h=exp(-std::abs(x)), y=1/sqrt(1+h*h);
            kp[i]=(x<0?h:1)*y;
            km[i]=(x<0?1:h)*y;
        }
        Tree next;
        for (auto& a:state) {
            double j=flux(a);
            advance(a,H,t-old);
            double l=norm(a.f);
            e0+=energy(a,H);
            fft(a.f,false);
            fft(a.v,false);
            next.push_back(child(a,km));
            next.push_back(child(a,kp));
            const auto& minus=next[next.size()-2];
            const auto& plus=next.back();
            assert(std::abs(flux(minus)+flux(plus)-j)<1e-10);
            assert(std::abs(norm(minus.f)+norm(plus.f)-l)<1e-10);
            e1+=energy(plus,H)+energy(minus,H);
        }
        assert(e1>=e0-1e-9 && e1<=e0/cos(eta)+1e-9);
        old=t;
        state.swap(next);
        Row p=law(state),marginal(pre.size());
        double lastFlip=0, jPlus=0;
        for (size_t i=0;i<p.size();++i) {
            marginal[i/2]+=p[i];
            if (k>0 && (i%2 != (i/2)%2)) lastFlip+=p[i];
            if (i>=p.size()/2) jPlus+=flux(state[i]);
            assert(std::abs(p[i]-p[p.size()-1-i])<1e-9);
            if (c==0) assert(std::abs(p[i]-1./p.size())<1e-10);
        }
        if (!k) firstFlux=jPlus;
        assert(std::abs(jPlus-firstFlux)<1e-9);
        if (verbose) std::cout<<k<<' '<<t<<' '<<lastFlip<<' '<<p.front()+p.back()
            <<' '<<tv(pre,marginal)<<' '<<e1/e0<<' '<<jPlus<<'\n';
    }
    return law(state);
}

int main() {
    std::cout<<std::setprecision(9);
    auto low=run(8192,.08,false);
    auto med=run(16384,.08,false);
    auto high=run(32768,.08,true);
    auto blind=run(8192,0,false);
    std::cout<<"TV(8192,16384) "<<tv(low,med)<<" TV(16384,32768) "<<tv(med,high)
             <<"\nzero-strength all_equal "<<blind.front()+blind.back()<<"\n";
    assert(tv(med,high)<1e-7);
}
