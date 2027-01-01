// Jump chain for KIT_SEED.md. Skip only replacements with no count change.
// c++ -std=c++17 -O2 kit_seed_paths.cpp -o /tmp/kit_seed_paths
#include <array>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>

struct Run {
    bool seeded, established;
    std::uint64_t changes;
};

Run path(std::mt19937_64& gen, int n, int j, int m, double same, double mixed) {
    bool seed = j != 0;
    std::uint64_t steps = 0;
    while (j+m > 0 && 10*j < n) {
        const int p = n-j-m;
        // Unnormalized offspring weights derived independently from packet totals.
        const double u = (1-same)*224*j+(1-mixed)*55*m;
        const double v = (112.5-55*mixed)*m+140*p;
        const double a = 224*same*j+u*u/(u+v);
        const double b = 110*mixed*m+2*u*v/(u+v);
        const double c = v*v/(u+v);
        // Each weight is the product of a departing count and a birth weight.
        const std::array<double,6> w{p*a, p*b, m*a, m*c, j*b, j*c};
        double total = 0;
        for (auto weight : w) total += weight;
        if (!(total > 0)) throw std::logic_error("no exit");
        double r = (gen() >> 11)*0x1p-53 * total;
        int i = 0;
        while (i < 5 && r >= w[i]) r -= w[i++];
        constexpr int dj[] = {1,0,1,0,-1,-1};
        constexpr int dm[] = {0,1,-1,-1,1,0};
        j += dj[i];
        m += dm[i];
        if (j < 0 || m < 0 || j+m > n) throw std::logic_error("invalid count");
        seed |= j > 0;
        ++steps;
    }
    return {seed, 10*j >= n, steps};
}

int main(int argc, char** argv) {
    std::mt19937_64 gen(2718281828ULL);
    constexpr int n = 40000, trials = 1000;
    if (argc == 2 && std::string(argv[1]) == "--choice") {
        // KIT_CHOICE.md. For a fixed rule, choose no local history.
        std::cout << "window same mixed everJJ hit10%\n";
        for (int window : {0,5,10,20}) {
            double fixed = (5+std::sqrt(345.0))/32;
            double same = window ? 1-std::pow(0.75,window) : fixed;
            double mixed = window ? 1-std::pow(6.0/7,window) : fixed;
            int seeded = 0, hit = 0;
            for (int i = 0; i < trials; ++i) {
                auto r = path(gen,n,0,2000,same,mixed);
                seeded += r.seeded;
                hit += r.established;
            }
            std::cout << window << ' ' << same << ' ' << mixed << ' '
                      << seeded << ' ' << hit << std::endl;
        }
        return 0;
    }
    if (argc != 1) throw std::invalid_argument("expected no option or --choice");
    std::cout << "slots trials k initialJJ mixed everJJ hit10% changes\n";
    for (auto [k,j,m] : {std::array<double,3>{.75,0,2000},
                         std::array<double,3>{.9,0,2000},
                         std::array<double,3>{.75,1,0},
                         std::array<double,3>{.75,0,2}}) {
        int seeded = 0, hit = 0;
        std::uint64_t changes = 0;
        for (int i = 0; i < trials; ++i) {
            auto r = path(gen,n,int(j),int(m),k,k);
            seeded += r.seeded;
            hit += r.established;
            changes += r.changes;
        }
        std::cout << n << ' ' << trials << ' ' << k << ' ' << j << ' '
                  << m << ' ' << seeded << ' ' << hit << ' ' << changes << std::endl;
    }
}
