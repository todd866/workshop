// Backward probability bounds on complete causal pasts. C++17, single thread.
// Input is emitted by kit_turns.py. The weights are rounded down independently.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Int = std::uint64_t;
constexpr Int unit = Int{1} << 32;
constexpr Int mass = Int{1} << 30;
constexpr int sites = 5, size = 1024;
using State = std::array<Int, size>;
using Counts = std::array<int, sites>;
using Phase = std::array<int, sites-1>;
constexpr Phase periods{3,5,7,11}, lefts{2,2,4,5};

void require(bool ok) {
    if (!ok) throw std::logic_error("invalid certificate data or cut");
}

// site 0 is the most significant base-four digit.
struct Group {
    int start;
    std::array<Int,4> w;
};
std::array<std::array<Group,256>,sites> kernel;
State target;

void read_table() {
    for (Int &v : target) {
        std::cin >> v;
        require(v <= 1);
        v *= mass;
    }
    for (int j=0; j<sites; ++j) {
        int stride = 1 << (2*(4-j));
        int row=0;
        for (int i=0; i<size; ++i) if ((i/stride)%4 == 0) {
            auto &g = kernel[j][row++];
            std::cin >> g.start;
            require(g.start == i);
            Int sum=0;
            for (auto &v : g.w) {
                std::cin >> v;
                require(v <= unit);
                sum += v;
            }
            require(sum <= unit && sum+4 > unit);
        }
        require(row == 256);
    }
    require(bool(std::cin));
}

// The weights in a group sum to at most 2^32, the vector is at most
// 2^30 and the four distinct entries are used once. No in-place overlap.
void back(State &v, int site) {
    int h = 1 << (2*(4-site));
    for (const auto &g : kernel[site]) {
        Int *a = &v[g.start];
        const auto &w=g.w;
        Int t=(a[0]*w[0]+a[h]*w[1]+a[2*h]*w[2]+a[3*h]*w[3]) >> 32;
        a[0]=a[h]=a[2*h]=a[3*h]=t;
    }
}

int head(const Phase &p, int edge, int turn) {
    return edge + ((p[edge]+turn)%periods[edge] >= lefts[edge]);
}

int needed(const Phase &p, int edge, int rootward, int count) {
    int t=0;
    for (int j=0; j<count; ) j += (head(p,edge,t++) == rootward);
    return t-count;
}

Counts past(const Phase &p, int root, int m) {
    Counts x{};
    x[root]=m;
    for (int e=root; e<4; ++e) x[e+1]=needed(p,e,e,x[e]);
    for (int e=root-1; e>=0; --e) x[e]=needed(p,e,e+1,x[e+1]);
    return x;
}

// Remove maximal events one at a time. In a complete past the first
// removal is the anchor. Reversing the tie rule gives another legal word.
std::vector<int> order(const Phase &p, Counts x, bool right) {
    std::vector<int> result;
    while (*std::max_element(x.begin(),x.end())>0) {
        int old = int(result.size());
        for (int i=0;i<sites;i++) {
            int j = right ? sites-1-i : i;
            if (!x[j]) continue;
            if (j>0 && head(p,j-1,x[j-1]+x[j]-1)!=j) continue;
            if (j<4 && head(p,j,x[j]+x[j+1]-1)!=j) continue;
            result.push_back(j);
            --x[j];
            break;
        }
        require(int(result.size())==old+1);
    }
    return result;
}

int main() {
    read_table();
    for (int m : {16,64,128}) {
        for (int root=0;root<sites;++root) {
            int shortest=1000000,longest=0, diff=0;
            Int low=mass, high=0;
            int arg=-1, initial=-1;
            for (int seed=0;seed<1155;++seed) {
                Phase p{};
                int z=seed;
                for (int e=0;e<4;++e) {p[e]=z%periods[e];z/=periods[e];}
                auto count=past(p,root,m);
                auto seq=order(p,count,false);
                require(seq.front()==root);
                auto other=order(p,count,true);
                require(other.front()==root);
                diff += other!=seq;
                int n=int(seq.size());
                shortest=std::min(n,shortest);
                longest=std::max(n,longest);
                State v=target;
                for (int j : seq) back(v,j);
                // Each row loses < 4/unit of mass. Each dot product
                // loses < 1/mass more. Together at most 2/mass per event.
                auto ends=std::minmax_element(v.begin(),v.end());
                if (*ends.first<low) {
                    low=*ends.first;
                    arg=seed;
                    initial=int(ends.first-v.begin());
                }
                high=std::max(high,*ends.second+2*n);
                if (seed==0 || seed==1154 || seed==413) {
                    std::cout << "witness " << m << " " << root << " " << seed;
                    for (int x : count) std::cout << " " << x;
                    for (int k : {0,1,337,1023}) std::cout << " " << v[k];
                    std::cout << "\n";
                }
            }
            std::cout << "bounds " << m << " " << root << " " << shortest << " "
                      << longest << " " << low << " " << high << " " << arg
                      << " " << initial << " " << diff << std::endl;
        }
    }
}
