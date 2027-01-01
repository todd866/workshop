// Numerical checks for CLOCK_DILATION.md. C++17, standard library only.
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

// Integrate the Fourier polynomial on the negative half-band for i*d/du.
// Zero padding gives non-circular lag correlations.
double wrong_mass(std::vector<Z>& a, int n, double& total, const Row& smooth, double& soft) {
    double s=0.;
    for (int j=0; j<n; ++j) s+=std::norm(a[j]);
    total+=s;
    fft(a,false);
    for (auto& x:a) x=std::norm(x);
    fft(a,true);
    double cross=0.;
    for (int k=1; k<n; k+=2) cross+=a[k].imag()/k;
    double w=0.;
    for (int k=1; k<n; ++k) w+=a[k].imag()*smooth[k];
    soft+=s/2+w/pi;
    double ans=s/2+2*cross/pi;
    assert(ans>=-1e-10*(1+s) && ans<=s+1e-10*(1+s));
    return ans;
}

// Three-dimensional radial evolution h=rF, Dirichlet at 0 and end+12.
struct Spectrum {
    double dk, moment, mass;
    std::vector<Z> profile; // k times the free half-wave amplitude
    Spectrum(int nr, int end, double coupling) {
        double dr=1./nr, dt=dr/2;
        int n=(end+12)*nr, last=2*end*nr;
        Row old(n+1), now(n+1), next(n+1), velocity(n+1);
        for (int j=1; j<n; ++j) {
            double r=j*dr;
            now[j]=r*std::exp(-r*r/2);
        }
        for (int m=0; m<=last; ++m) {
            double v=coupling*coupling*std::exp(-2*m*dt);
            for (int j=1; j<n; ++j) {
                double delta=.25*(now[j+1]-2*now[j]+now[j-1])
                            -dt*dt*v*(j*dr)*(j*dr)*now[j];
                next[j]=(m ? 2*now[j]-old[j]+delta : now[j]+delta/2);
            }
            if (m==last) {
                for (int j=1; j<n; ++j) velocity[j]=(next[j]-old[j])/(2*dt);
            } else {
                old.swap(now); now.swap(next);
            }
        }
        dk=1./nr;
        for (int l=0; l<10*nr+2; ++l) {
            double k=l*dk, h=0, v=0;
            for (int j=1; j<n; ++j) {
                double r=j*dr, sn=std::sin(k*r);
                h+=now[j]*sn;
                v+=velocity[j]*(l ? sn/k : r);
            }
            profile.push_back(std::polar(.5*dr*std::sqrt(2/pi), k*end)*Z(h,v));
        }
        // k=z^2 removes the endpoint singularity.
        double top=0, bottom=0;
        for (int l=0; l<20000; ++l) {
            double dz=std::sqrt(10.)/20000, z=(l+.5)*dz;
            double weight=2*dz*std::norm(at(z*z));
            top+=weight; bottom+=weight*z;
        }
        moment=top/bottom; mass=bottom;
    }
    Z at(double k) const {
        if (k>=10) return 0.;
        int l=int(k/dk);
        double u=k/dk-l;
        return (1-u)*profile[l]+u*profile[l+1];
    }
};

// Independent nonoscillatory representation of the Mellin constant.
double universal() {
    double sum=0, h=.001;
    for (int j=0; j<120000; ++j) {
        double s=(j+.5)*h;
        sum+=h/((s*s+pi*pi)*std::sqrt(2*std::cosh(s/2)));
    }
    return std::sqrt(pi/2)*sum;
}

double sample(const Spectrum& f, int t, int resolution, double& soft_rate) {
    const int n=t*128*resolution, nb=100*resolution;
    const double lo=-17, hi=std::log(10.), du=(hi-lo)/n, db=(hi-lo)/nb;
    double total=0, wrong=0, soft=0;
    // Smooth sign with eta=0.1. Integrate tanh against Fourier lags.
    // Extending the sech^2 derivative integral past pi costs O(exp(-2*pi*eta/du)).
    const double eta=.1;
    assert(eta/du>10);
    Row smooth(n);
    for (int k=1; k<n; ++k) {
        double y=pi*k*du/(2*eta);
        smooth[k]=(y/std::sinh(y) - (k%2 ? -1. : 1.))/k;
    }
    std::vector<Z> a(2*n);
    Row p(n);
    for (int l=0; l<n; ++l) p[l]=std::exp(lo+(l+.5)*du);
    for (int j=0; j<nb; ++j) {
        double b=std::exp(lo+(j+.5)*db);
        std::fill(a.begin(), a.end(), 0.);
        for (int l=0; l<n; ++l) {
            double k=std::sqrt(b*b+p[l]*p[l]);
            if (k>=10) break;
            a[l]=std::sqrt(p[l])*b*f.at(k)*std::polar(1.,-k*t)/k;
        }
        wrong+=wrong_mass(a,n,total,smooth,soft);
    }
    // Integrating the half-plane gives the same mass as the radial norm.
    assert(std::abs(total*du*db/f.mass-1) < .002);
    soft_rate=1-soft/total;
    return wrong/total;
}

int main() {
    std::cout<<std::fixed<<std::setprecision(8);
    const double c=universal();
    std::cout<<"Mellin constant "<<c<<'\n';
    Spectrum check(160,12,0.);
    // Free Gaussian. Its k-space profile is k exp(-k^2/2)/2.
    assert(std::abs(check.moment-std::tgamma(1.25)/std::tgamma(1.5)) < .001);
    assert(std::abs(check.mass-std::sqrt(pi)/16)<.001);
    Row coarse, fuzzy;
    for (int m: {1,2}) {
        Spectrum f(80*m,8+2*m,1.);
        double limit=c*f.moment;
        std::cout<<"grid "<<m<<"  half-wave mass "<<f.mass
                 <<"  predicted sqrt(t)*error "<<limit<<'\n';
        std::cout<<" t    accuracy     sqrt(t)*error    soft accuracy\n";
        int j=0;
        for (int t: {16,32,64,128}) {
            double rate=0;
            double err=sample(f,t,m,rate);
            std::cout<<std::setw(3)<<t<<"   "<<1-err<<"   "<<std::sqrt(t)*err<<"   "<<rate<<'\n';
            if (m==1) { coarse.push_back(err); fuzzy.push_back(rate); }
            else {
                assert(std::abs(err-coarse[j])<.002);
                assert(std::abs(rate-fuzzy[j])<.002);
                ++j;
            }
        }
    }
}
