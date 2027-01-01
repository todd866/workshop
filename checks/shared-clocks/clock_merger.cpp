// CLOCK_MERGER.md. Deterministic finite controls and seeded experiments.
// Compile with g++ -std=c++17 -O3 -Wall -Wextra -Werror clock_merger.cpp
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <vector>

using R = long double;

void local() {
    constexpr int L=79, steps=24;
    using Lane=std::array<int,L>;
    std::mt19937 rng(617);
    int checks=0;
    for(int rep=0;rep<150;++rep) {
        Lane left{},right{},value{},x{},delay{};
        for(int i=0;i<L;++i) {
            x[i]=int(rng()%3)-1;
            delay[i]=int(rng()%11);
        }
        for(int n=0;n<steps;++n) {
            std::rotate(left.begin(),left.begin()+1,left.end());
            std::rotate(right.begin(),right.end()-1,right.end());
            for(int i=0;i<L;++i) {
                int a=(delay[i]==n)*x[i];
                value[i]+=left[i]+right[i]+a;
                left[i]+=a;
                right[i]+=a;
                int sum=0;
                for(int k=-n;k<=n;++k) {
                    int j=(i+k+L)%L;
                    if(delay[j]+std::abs(k)<=n) sum+=x[j];
                }
                assert(value[i]==sum);
                ++checks;
            }
        }
        for(int n=steps-1;n>=0;--n) {
            for(int i=0;i<L;++i) {
                int a=(delay[i]==n)*x[i];
                value[i]-=left[i]+right[i]-a;
                left[i]-=a;
                right[i]-=a;
            }
            std::rotate(left.begin(),left.end()-1,left.end());
            std::rotate(right.begin(),right.begin()+1,right.end());
        }
        assert(left==Lane{} && right==Lane{} && value==Lane{});
    }
    std::cout<<checks<<" site/cone checks and 150 exact reversals\n";
}

// Enumerate every first-alignment delay assignment in the cone.
void first() {
    for(int p=2;p<=5;++p) for(int n=0;n<p;++n) {
        int total=p,good=p-n-1;
        for(int j=1;j<=n;++j) {
            total*=p*p;
            good*=(p-j)*(p-j);
        }
        int count=0;
        for(int w=0;w<total;++w) {
            int v=w,first=p;
            for(int k=-n;k<=n;++k) {
                first=std::min(first,v%p+std::abs(k));
                v/=p;
            }
            count+=first>n;
        }
        assert(count==good);
    }
    for(int p:{100,10000,1000000}) {
        int n=int(std::sqrt(p));
        R z=1-R(n+1)/p;
        for(int j=1;j<=n;++j) z*=std::pow(1-R(j)/p,2);
        std::cout<<"P "<<p<<" Pr(first > sqrt(P)) "<<z<<"\n";
    }
}

// Set T=P-1 outside [1-m,m]. Core delays can vary arbitrarily.
// At n=m+P-1 the two receivers get opposite endpoints if the core cancels.
void endpoints() {
    int checked=0;
    for(int p=1;p<=10;++p) for(int m=1;m<=12;++m) {
        for(int i=-m-p-1;i<=m+p+2;++i) {
            bool core=(i>=1-m && i<=m);
            for(int delay=core?0:p-1;delay<p;++delay) {
                assert((delay+std::abs(i)<=m+p-1)==(core || i==-m));
                assert((delay+std::abs(i-1)<=m+p-1)==(core || i==m+1));
                ++checked;
            }
        }
    }
    std::cout<<checked<<" paired cone-membership checks including P=1\\n";
}

template<int d> struct Detector {
    std::array<int,d> v{};
    std::array<double,d> u{};
    double h=0;
    int arrivals=0;
    void add(uint32_t word) {
        for(int i=0;i<d;++i) v[i]+=((word>>i)&1U)?1:-1;
        ++arrivals;
    }
    void step() {
        double r=0;
        for(int i=0;i<d;++i) r+=double(v[i])*v[i];
        double inv=r?1/std::sqrt(r):0;
        for(int i=0;i<d;++i) {
            double next=v[i]*inv,change=next-u[i];
            h+=change*change;
            u[i]=next;
        }
    }
    double dist(const Detector& other) const {
        double r=0;
        for(int i=0;i<d;++i) r+=std::pow(u[i]-other.u[i],2);
        return std::sqrt(r);
    }
};

template<int d> void follow(bool sparse,int reps) {
    constexpr int top=18,N=1<<top,P=8;
    std::mt19937 rng(4717+d);
    std::array<R,top+1> distance{},turn{},drift{},opposed{},total{};
    struct Event {int time; int site; uint32_t word;};
    std::vector<Event> events;
    events.reserve(2*N+5);
    for(int rep=0;rep<reps;++rep) {
        events.clear();
        for(int k=0;k<=N+1;++k) {
            int64_t pos=sparse?int64_t(k)*k:k;
            if(pos>N+1) break;
            for(int sign:{1,-1}) {
                if(k==0 && sign==-1) continue;
                events.push_back({int(rng()%P),int(pos*sign),uint32_t(rng())});
            }
        }
        std::array<Detector<d>,2> det{};
        size_t start=0;
        double maxdrift=0,delta=0;
        bool opposite=false;
        int b=0;
        for(int n=0;n<=N;++n) {
            while(start<events.size() && std::abs(events[start].site)<n-P) ++start;
            bool dirty=false;
            for(size_t j=start;j<events.size() && std::abs(events[j].site)<=n+1;++j) {
                auto e=events[j];
                for(int y=0;y<=1;++y) if(e.time+std::abs(e.site-y)==n) {
                    det[y].add(e.word);
                    dirty=true;
                }
            }
            if(dirty) {
                for(auto &s:det) s.step();
                opposite|=det[0].dist(det[1])>1.99999999;
                maxdrift=std::max(maxdrift,std::abs(det[0].h-det[1].h-delta));
            }
            if(n==(1<<b)) {
                distance[b]+=det[0].dist(det[1]);
                drift[b]+=maxdrift;
                opposed[b]+=opposite;
                total[b]+=det[0].arrivals;
                turn[b]+=det[0].h;
                delta=det[0].h-det[1].h;
                opposite=false; maxdrift=0;
                ++b;
            }
        }
    }
    for(int i:{10,14,18}) {
        std::cout<<d<<" "<<(sparse?"square":"full")<<" "<<(1<<i)<<" "
                 <<total[i]/reps<<" "<<distance[i]/reps<<" "<<drift[i]/reps
                 <<" "<<opposed[i]/reps<<" "<<(turn[i]-turn[i-4])/(reps*std::log(16.))<<"\n";
    }
}
int main() {
    std::cout<<std::setprecision(7);
    local();
    first();
    endpoints();
    std::cout<<"d sites n mean_count mean_gap mean_max_offset_change last_block_opposition slope_vs_log_n\n";
    follow<1>(false,48);
    follow<2>(false,48);
    follow<3>(false,48);
    follow<4>(false,48);
    follow<3>(true,1024);
}
