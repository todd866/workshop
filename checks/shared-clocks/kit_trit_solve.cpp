// Fast candidate vectors. kit_trit.py independently certifies the residuals.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using I = __int128_t;
using namespace std;
constexpr I S = I(900000000000000LL)*100000000000000LL; // 9 * 10^28
constexpr int B = 120*64;

void send(const vector<I>& v) {
    for (I z : v) {
        assert(z >= 0);
        for (int i=0; i<16; ++i) {
            cout.put(char(z & 255));
            z >>= 8;
        }
    }
    cout.flush();
}

struct Edge {int to, w, actor, paid;};

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int n, m;
    cin >> n >> m;
    vector<vector<Edge>> P(n), Q(m);
    vector<int> r(n), tree(n);
    for (int i=0; i<n; ++i) {
        int k;
        cin >> r[i] >> tree[i] >> k;
        P[i].resize(k);
        for (auto &e : P[i]) cin >> e.to >> e.w;
    }
    for (auto &row : Q) {
        int k;
        cin >> k;
        row.resize(k);
        for (auto &e : row) cin >> e.to >> e.w >> e.actor >> e.paid;
    }
    assert(cin);
    vector<I> v(n);
    for (int it=0; it<5000; ++it) {
        bool changed=false;
        for (int i=n-1; i>=0; --i) {
            I sum=0;
            for (const auto &e : P[i]) sum+=e.w*v[e.to];
            I z=(64*S*r[i]+63*sum)/B;
            changed |= v[i]!=z;
            v[i]=z;
        }
        if (!changed) break;
    }
    send(v);
    // Separate outcome, never used when choosing a policy.
    v.assign(n,0);
    for (int it=0; it<5000; ++it) {
        bool changed=false;
        for (int i=n-1; i>=0; --i) {
            I sum=0;
            for (const auto &e : P[i]) sum+=e.w*v[e.to];
            I z=tree[i] ? S : (63*sum)/B;
            changed |= v[i]!=z;
            v[i]=z;
        }
        if (!changed) break;
    }
    send(v);

    // Marginal of one site is sufficient. Forward propagation rounds down.
    int site,k;
    while (cin >> site >> k) {
        array<array<int,4>,3> f{};
        for (int i=0; i<3; ++i)
            for (int j=0; j<k; ++j) cin >> f[i][j];
        int stride=k+1;
        vector<I> z(m*stride), a(m*stride), b(m*stride);
        for (int i=0;i<9;++i) a[i*stride+k]=S/9;
        for (int it=0; it<5000; ++it) {
            bool active=false;
            for (int i=0; i<m; ++i) {
                for (int j=0;j<stride;++j) {
                    int u=i*stride+j;
                    if (!a[u]) continue;
                    active=true;
                    z[u]+=a[u];
                    for (const auto &e : Q[i]) {
                        int target = j==k ? ((e.paid>>site)&1 ? 0:k) : f[e.actor][j];
                        b[e.to*stride+target]+=a[u]*(63*e.w)/B;
                    }
                    a[u]=0;
                }
            }
            if (!active) break;
            a.swap(b);
        }
        send(z);
    }
}
