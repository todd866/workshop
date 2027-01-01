// Downward-rounded first-passage probabilities. A missing path can only
// decrease an entry. The caller bounds missing mass by complementary outcomes.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U = uint64_t;
using W = __uint128_t;
constexpr U S = U(1)<<50;
constexpr int G = 8;
struct Edge {int dst; U w;};
int main(int argc,char**argv) {
    const int L=argc>1 ? stoi(argv[1]) : 30000;
    const int band=argc>2 ? stoi(argv[2]) : 1024;
    unsigned n,k,b;
    cin>>n>>k>>b;
    assert(cin && n==7 && k>0 && k<=14 && b==192 && L>0 && L<=100000 && band>0);
    using Row = vector<U>;
    vector<Row> surv(G,Row(L)), hit(G,Row(L)), tagged(G,Row(L)), plain(G,Row(L));
    for (int d=0;d<G;d++) {
        int h;cin>>h;
        assert(cin && h>0 && h<=2000);
        Row x(h),y(h);
        vector<vector<Edge>> edges(h);
        unsigned roots=0;
        for (int i=0;i<h;i++) {
            unsigned init,size;
            cin>>init>>size;
            roots+=init;
            assert(init<=n && size<=8);
            x[i]=S*init/n;
            U sum=0;
            while(size--){
                int to;U w;
                cin>>to>>w;
                assert(cin && to>=-1-int(k) && to<h && w<=b);
                edges[i].push_back({to,w});
                sum+=w;
            }
            assert(sum==b);
        }
        assert(roots==n);
        for (int i=0;i<L;i++) {
            fill(y.begin(),y.end(),0);
            U total=0,a=0,t=0;
            for (int u=0;u<h;u++) {
                total+=x[u];
                for (auto e:edges[u]) {
                    U mass=x[u]*e.w;
                    if (e.dst>=0) y[e.dst]+=mass;
                    else { a+=mass; t+=mass*(-1-e.dst); }
                }
            }
            assert(total<=S && a<=S*b && t<=a*k);
            surv[d][i]=total;
            hit[d][i]=a/b;
            tagged[d][i]=t/(b*k);
            plain[d][i]=(k*a-t)/(b*k);
            for(auto &v:y)v/=b;
            x.swap(y);
        }
    }
    // Paths through the lattice of opportunity counts. prev[j] is the
    // probability of reaching (i,j) before the next fair choice of group.
    Row prev(L);
    W wins[G][G]={}, tags[G][G]={}, ord[G][G]={};
    for(int i=0;i<L;i++){
        W sums[G]={};
        U west=0;
        for(int j=max(0,i-band);j<min(L,i+band+1);j++) {
            U v=(!i && !j)?S:(prev[j]+west)/2;
            prev[j]=west=v;
            if(v)for(int e=0;e<G;e++) sums[e]+=W(v)*surv[e][j];
        }
        for(int e=0;e<G;e++) {
            U rival=sums[e]/(2*S);
            assert(rival<=S);
            for(int d=0;d<G;d++) {
                wins[d][e]+=W(hit[d][i])*rival;
                tags[d][e]+=W(tagged[d][i])*rival;
                ord[d][e]+=W(plain[d][i])*rival;
            }
        }
    }
    for(int d=0;d<G;d++)for(int e=0;e<G;e++)
        cout<<d<<" "<<e<<" "<<U(wins[d][e]/S)<<" "<<U(tags[d][e]/S)<<" "<<U(ord[d][e]/S)<<"\n";
}
