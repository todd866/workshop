// Generate lower estimates. The Python checker verifies the Bellman
// inequalities independently and bounds the missing mass from above.
#include <array>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>

using Row = std::array<std::int64_t, 4>;
using Arc = std::pair<int, int>;
constexpr std::int64_t unit = 1000000000000000LL;
int main() {
    int n;
    if (!(std::cin >> n) || n <= 0 || n > 350000) return 1;
    std::vector<Row> lower(n);
    std::vector<std::vector<Arc>> graph(n);
    std::vector<int> transient;
    for (int i = 0; i < n; ++i) {
        int label, degree;
        if (!(std::cin >> label >> degree) || label < -1 || label > 3 ||
            degree < 0 || degree > 120) return 2;
        if (label >= 0) lower[i][label] = unit;
        else transient.push_back(i);
        int sum = 0;
        for (int j = 0; j < degree; ++j) {
            int dest, weight;
            if (!(std::cin >> dest >> weight) || dest < 0 || dest >= n ||
                weight < 1 || weight > 120) return 3;
            graph[i].emplace_back(dest, weight);
            sum += weight;
        }
        if (sum != (label < 0 ? 120 : 0)) return 4;
    }
    for (int pass = 0; pass < 6000; ++pass) {
        bool changed = false;
        for (int i : transient) {
            Row row{};
            for (const auto& edge : graph[i]) {
                const auto& other = lower[edge.first];
                for (int k = 0; k < 4; ++k) row[k] += edge.second * other[k];
            }
            for (auto& v : row) v /= 120;
            changed |= lower[i] != row;
            lower[i] = row;
        }
        if (!changed) break;
    }
    for (const auto& row : lower) {
        for (auto v : row) std::cout << v << ' ';
        std::cout << '\n';
    }
}
