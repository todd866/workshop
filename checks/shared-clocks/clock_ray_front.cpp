// Finite-chain check of CLOCK_RAY_FRONT.md. No frequency or handover
// times enter the integrator. Time in this program is physical model time.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <vector>

constexpr int N = 5, order = 19;
using Vec = std::vector<double>;
using Poly = std::array<double,order+1>;
using Row = std::array<double,N>;

double eval(const Poly& p, double t) {
    double s = p.back();
    for (int i=order-1; i>=0; --i) s = s*t+p[i];
    return s;
}

double integral(const Poly& p, double t) {
    // Integral of squared mouth velocity in fractional step coordinates.
    double a[2*order+1] = {};
    for (int i=0; i<=order; ++i)
        for (int j=0; j<=order; ++j) a[i+j] += p[i]*p[j];
    double s = 0;
    for (int i=2*order; i>=0; --i) s = s*t+a[i]/(i+1);
    return t*s;
}

struct Output {
    std::vector<double> times;
    double remainder;
};

Output experiment(int sender, int depth, double dt, double eps, double horizon) {
    const double fee=.001;
    const int m=depth*N;
    Vec x(m), v(m), a(m), b(m), next(m), X(m), V(m);
    v[0]=sender;
    v[1]=1;
    int front=1;
    Row account{};
    double now=0;
    std::vector<double> times;
    while (now<horizon) {
        double h=std::min(dt, horizon-now);
        std::array<Poly,N> local{};
        Poly gap{};
        auto advance=[&](double step) {
            a=x;
            b=v;
            X=x;
            V=v;
            for (int j=0; j<N; ++j) local[j][0]=v[j];
            gap[0]=a[front]-a[front+1];
            for (int k=1; k<=order; ++k) {
                const double c=step/k;
                for (int j=0; j<N; ++j)
                    next[j]=a[j+N]-(j==1?3.9:3.5)*a[j]-eps*b[j];
                for (int j=0; j<front; ++j) {
                    double f=(j==0?.15:.1)*(a[j+1]-a[j]);
                    next[j]+=f;
                    next[j+1]-=f;
                }
                for (int j=N; j<m-N; ++j) next[j]=a[j-N]+a[j+N]-3*a[j];
                for (int j=m-N; j<m; ++j) next[j]=a[j-N]-3*a[j];
                for (int j=0; j<m; ++j) {
                    a[j]=c*b[j];
                    b[j]=c*next[j];
                    X[j]+=a[j];
                    V[j]+=b[j];
                }
                for (int j=0; j<N; ++j) local[j][k]=b[j];
                gap[k]=a[front]-a[front+1];
            }
        };
        advance(h);
        double stop=1;
        bool attach=false;
        if (gap[0]*eval(gap,1)<0) {
            double l=0,r=1;
            for (int k=0; k<48; ++k) {
                double s=(l+r)/2;
                if (gap[0]*eval(gap,s)>0) l=s;
                else r=s;
            }
            if (account[front]+eps*h*integral(local[front],r)>=fee) {
                // End this step at the zero. Repeat a shortened Taylor step
                // for the entire field before changing the coupling.
                stop=r;
                attach=true;
                assert(std::abs(eval(gap,stop))<1e-12);
            }
        }
        for (int j=0; j<N; ++j) account[j]+=eps*h*integral(local[j],stop);
        if (attach) {
            advance(stop*h);
            assert(std::abs(X[front]-X[front+1])<1e-11);
            times.push_back(now+stop*h);
            ++front;
            assert(front+1<N);
        }
        now+=stop*h;
        x.swap(X);
        v.swap(V);
    }
    // Account includes both payments and unspent collections.
    double sum=0;
    for (int j=0; j<m; ++j) {
        sum+=.5*(v[j]*v[j]+(j<N?(j==1?3.9:3.5):3)*x[j]*x[j]);
        if (j>=N) sum-=x[j-N]*x[j];
    }
    for (int j=0; j<front; ++j)
        sum+=.5*(j==0?.15:.1)*std::pow(x[j]-x[j+1],2);
    for (double y:account) sum+=y;
    assert(std::abs(sum-2.5)<1e-8);
    std::printf("sender %+d eps %.5f length %d dt %.2f, switches",sender,eps,depth,dt);
    for (double t:times) std::printf(" %.7f", t);
    std::printf(", tip collected %.9f, budget error %.3g\n",account[front],sum-2.5);
    std::fflush(stdout);
    return {times,account[front]};
}

int main() {
    for (int scale : {1,4}) for (int sign : {2,-2}) {
        int length=scale==1?850:1950;
        double eps=.001/scale;
        double time=scale==1?1300:4000;
        auto b=experiment(sign, length, .40, eps, time);
        auto c=experiment(sign, length+200, .25, eps, time);
        assert(b.times.size()==(sign==2?1u:2u));
        assert(b.times.size()==c.times.size());
        for (size_t j=0; j<b.times.size(); ++j)
            assert(std::abs(b.times[j]-c.times[j])<1e-6);
        assert(std::abs(b.remainder-c.remainder)<1e-9);
    }
}
