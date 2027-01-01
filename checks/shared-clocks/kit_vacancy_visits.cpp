// Candidate discounted visit counts. Validation is independent Python arithmetic.
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using I = __int128_t;
constexpr I S = I(9000000000000LL)*10000000000000LL;
struct Edge {int target, w;};
using namespace std;

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int n;
    while (cin >> n) {
        assert(n>=9 && n<=600000);
        vector<vector<Edge>> rows(n);
        for (auto &row : rows) {
            int m;
            cin >> m;
            assert(m>=0 && m<=120);
            row.resize(m);
            int sum=0;
            for (auto &e : row) {
                cin >> e.target >> e.w;
                assert(0<=e.target && e.target<n && 0<e.w);
                sum+=e.w;
            }
            assert(sum==120 || sum==0);
        }
        assert(cin);
        vector<int> front, next;
        vector<I> a(n), b(n), z(n);
        for (int i=0;i<9;++i) {
            front.push_back(i);
            a[i]=S/9;
        }
        for (int step=0; !front.empty() && step<5000; ++step) {
            for (int i : front) {
                I v=a[i];
                a[i]=0;
                z[i]+=v;
                for (const auto &e : rows[i]) {
                    I y=v*(63*e.w)/(120*64);
                    if (!y) continue;
                    if (!b[e.target]) next.push_back(e.target);
                    b[e.target]+=y;
                }
            }
            front.swap(next);
            next.clear();
            a.swap(b);
        }
        for (I v : z) {
            assert(v>=0 && v<=64*S);
            for (int j=0;j<16;++j) {
                cout.put(char(v&255));
                v >>= 8;
            }
        }
        cout.flush();
    }
}
