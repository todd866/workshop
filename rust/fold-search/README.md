# `fold-search` — Combinatorial Brute-Force Pattern Discovery

Pure-`std`, zero-dependency Rust engine running five deterministic brute-force / exhaustive searches with explicit look-elsewhere controls to discover genuine structural patterns — and kill false numerology — across the dimensional-unification ontology.

Full tables and raw numbers: [`RESULTS.md`](RESULTS.md) · [`results.json`](results.json).

## Summary of Discoveries & Null Checks

| Search | Module | Search Space | Honest Finding |
|---|---|---|---|
| **1. Prime resonances** | `src/prime_resonances.rs` | `64,666` canonical vectors (`d = 2..6`) | Decay slope `-d ln Δ / dL` jumps **`0.119 → 0.262 → 0.633 → 0.723 → 0.925`**; `d = 6` achieves **`93×`** tighter detuning at `L ≤ 8` than `d = 2`. Monster lock: `2·3⁷ / (5⁴·7) = 4374/4375` (`Δ = 2.29e-4`). |
| **2. `S_8` reversible bridges** | `src/reversible_bridges.rs` | **All `8! = 40,320` permutations** | **Null:** prime cycles (`0.8600` bits) ≈ power-of-2 cycles (`0.8608` bits). **Surprise:** only **`384 / 40,320` (`0.95%`)** translate losslessly (`|J| = 4`); **`23,040` (`57.1%`)** hit max incompatibility (`|J| = 8`), and `(1^8)` is the worst bridge (`1.000` bit). |
| **3. Prime-crust subsets** | `src/crust_partition_search.rs` | **`65,534` subsets × 5 `β`s + `59,049` 3-way** | **Look-elsewhere kill:** at `β = 1.10`, **`6,369 / 65,534` (`9.72%`)** fall within `±5%` of Planck `5.39` purely by combinatorics (`99` 3-way partitions hit `d ≤ 0.03`). Subset picking is numerology; only dynamical freeze-out counts. |
| **4. Graph spectral dimension** | `src/graph_dimension_search.rs` | `10` topologies + `200` 4-regular expanders | Rediscovered `C_4 × C_4 ≅ Q_4` (`λ₂ = 2.000`, `eff = 0.500`). Random 4-reg expander beats `Q_4` on Cheeger cut (`1.250` vs `1.000`). Prime-gap/Cunningham graphs are clustered bottlenecks (`λ₂ = 0.756` at `n = 16`, `0.369` at `n = 24`). |
| **5. Blind Yang–Baxter scan** | `src/braid_algebra_search.rs` | `27,240` `(δ, θ)` pairs, no hardcoding | Rediscovered the **exact continuous Jones–Temperley–Lieb locus** `cos θ = 1 / (2 sin(δ/2))` (`δ ∈ (π/3, π]`, max residual **`2.44e-15`**) across `29` refined solutions, containing both Fibonacci (`SU(2)_3`) and Ising (`SU(2)_2`). |
| **6. Composite vs. prime & partial dim** | `src/composite_vs_prime.rs` | `7` bases + `T^4` correlation dim + `D₂(β)` | Composites `{6, 4, 9}` generate exact `Δ = 0` locks; Prime `7`, `π`, and `φ` generate zero. On `T^4`, `d_corr(λ=1)`: Prime `7` = **`4.504`** vs. Composite `6` = **`3.346`**. Prime gas crosses `D₂ = 4` (`β = 2.026`), `3` (`β = 2.425`), `9/4` (`β = 3.064`). |
| **7. Dynamical 64-prime freeze-out** | `src/dynamical_freezeout.rs` | `4` `α` exponents × `25` `H_quench` values | Honest sensitivity: `|d ln R / d ln H|` drops **`2.60 → 1.20 → 0.59 → 0.48`** as `α` grows (`0.5 → 2.0`), showing quench rate *calibrates* rather than uniquely predicts `5.39`. |

## Formal Lean 4 Bridge

- [`lean/dimensional-unification/DimensionalUnification/Hangs/PartialDimensionAndBraids.lean`](../../lean/dimensional-unification/DimensionalUnification/Hangs/PartialDimensionAndBraids.lean) — proves `composite_collapses_resonance_to_zero`, `distinct_primes_never_resonate`, `partial_dimension_interpolates_3_to_4`, `jones_temperley_lieb_curve_bounds`, and `fibonacci_golden_ratio_point`.

## Figures

- [`figures/fig1_prime_resonance_frontier.svg`](figures/fig1_prime_resonance_frontier.svg)
- [`figures/fig2_s8_translation_spectrum.svg`](figures/fig2_s8_translation_spectrum.svg)
- [`figures/fig3_crust_partition_landscape.svg`](figures/fig3_crust_partition_landscape.svg)
- [`figures/fig4_yang_baxter_landscape.svg`](figures/fig4_yang_baxter_landscape.svg)
- [`figures/fig5_partial_dim_composite_vs_prime.svg`](figures/fig5_partial_dim_composite_vs_prime.svg)
- [`figures/fig6_dynamical_freezeout.svg`](figures/fig6_dynamical_freezeout.svg)

## Reproduce

```sh
cargo test --manifest-path rust/Cargo.toml -p fold-search
cargo run --release --manifest-path rust/Cargo.toml -p fold-search -- --out-dir rust/fold-search
```
