# Combinatorial Brute-Force Pattern Discovery (`fold-search`) — Results

## 1. Prime-Oscillator Near-Resonance Pareto Frontier

| Dim `d` | `max L1` | Vectors checked | Decay slope `-d ln Δ / dL` | Best `Δ` at `L1 ≤ 8` | Frontier pts |
|---:|---:|---:|---:|---:|---:|
| 2 | 40 | 1640 | 0.119 | 1.178e-1 | 6 |
| 3 | 24 | 9824 | 0.262 | 4.082e-2 | 9 |
| 4 | 14 | 14980 | 0.633 | 7.968e-3 | 9 |
| 5 | 10 | 18182 | 0.723 | 4.124e-3 | 9 |
| 6 | 8 | 20040 | 0.925 | 1.271e-3 | 7 |

Top 8 magic locks (`Q = 1 / (Δ L²)`):

| Dim | `L1` | Ratio | `Δ` | `Q` |
|---:|---:|---|---:|---:|
| 4 | 13 | `2*3^7/5^4*7` | 2.286e-4 | 25.9 |
| 4 | 12 | `2^5*3*5^2/7^4` | 4.166e-4 | 16.7 |
| 6 | 8 | `3^2*5^2*7/11^2*13` | 1.271e-3 | 12.3 |
| 6 | 6 | `5*13^2/7*11^2` | 2.364e-3 | 11.7 |
| 5 | 9 | `2^2*3^3*5/7^2*11` | 1.854e-3 | 6.7 |
| 5 | 8 | `2*11^2/3^5` | 4.124e-3 | 3.8 |
| 6 | 5 | `2*3*13/7*11` | 1.290e-2 | 3.1 |
| 5 | 6 | `2*7^2/3^2*11` | 1.015e-2 | 2.7 |

## 2. Exhaustive `S_8` (`40,320` Permutations) Record-Translation Spectrum

- Global mean join: **`7.4286`** (`0.8571` bits); pure prime cycles: **`0.8600`** bits; power-of-2 cycles: **`0.8608`** bits
- Perfect translatable (`|J|=4`): **`384`** / `40,320`; maximally incompatible (`|J|=8`): **`23040`** / `40,320`

| Cycle type | Count | Mean `|J|` | Range | Mean bits | Tag |
|---|---:|---:|---|---:|---|
| `(3,3,1,1)` | 1120 | 7.4000 | `4-8` | 0.8500 | mixed |
| `(4,3,1)` | 3360 | 7.4000 | `4-8` | 0.8500 | mixed |
| `(6,1,1)` | 3360 | 7.4000 | `4-8` | 0.8500 | mixed |
| `(7,1)` | 5760 | 7.4000 | `4-8` | 0.8500 | mixed |
| `(4,2,1,1)` | 2520 | 7.4286 | `4-8` | 0.8571 | pow2 |
| `(4,4)` | 1260 | 7.4286 | `4-8` | 0.8571 | pow2 |
| `(5,1,1,1)` | 1344 | 7.4286 | `6-8` | 0.8571 | mixed |
| `(5,2,1)` | 4032 | 7.4286 | `4-8` | 0.8571 | mixed |
| `(5,3)` | 2688 | 7.4286 | `6-8` | 0.8571 | prime |
| `(8)` | 5040 | 7.4286 | `4-8` | 0.8571 | pow2 |
| `(3,2,1,1,1)` | 1120 | 7.4571 | `4-8` | 0.8643 | mixed |
| `(3,2,2,1)` | 1680 | 7.4571 | `6-8` | 0.8643 | mixed |
| `(3,3,2)` | 1120 | 7.4571 | `6-8` | 0.8643 | prime |
| `(6,2)` | 3360 | 7.4571 | `4-8` | 0.8643 | mixed |
| `(2,2,2,1,1)` | 420 | 7.4857 | `6-8` | 0.8714 | pow2 |
| `(4,1,1,1,1)` | 420 | 7.4857 | `6-8` | 0.8714 | pow2 |
| `(4,2,2)` | 1260 | 7.4857 | `4-8` | 0.8714 | pow2 |
| `(2,2,1,1,1,1)` | 210 | 7.5429 | `4-8` | 0.8857 | pow2 |
| `(2,2,2,2)` | 105 | 7.5429 | `4-8` | 0.8857 | prime |
| `(3,1,1,1,1,1)` | 112 | 7.5714 | `6-8` | 0.8929 | mixed |
| `(2,1,1,1,1,1,1)` | 28 | 7.7143 | `6-8` | 0.9286 | pow2 |
| `(1,1,1,1,1,1,1,1)` | 1 | 8.0000 | `8-8` | 1.0000 | pow2 |

## 3. Exhaustive `65,534` Prime-Crust Subsets & `59,049` 3-Way Partitions

| `β` | Hits `±5%` Planck | Null rate | Best canonical subset | Ratio | Rel. err |
|---:|---:|---:|---|---:|---:|
| 1.100 | 6369 | 9.72% | `prefix K=3` | 5.724 | 6.2% |
| 1.250 | 1608 | 2.45% | `prefix K=1` | 5.894 | 9.4% |
| 1.333 | 1147 | 1.75% | `twin {5,7}` | 5.699 | 5.8% |
| 1.500 | 908 | 1.39% | `singleton {3}` | 4.749 | 11.9% |
| 2.000 | 1116 | 1.70% | `primes 1 mod 4 (first 16)` | 4.564 | 15.3% |

`3^10 = 59,049` 3-way ceiling partitions of `{2..29}`: `99` hits within `d ≤ 0.03` of `(0.049, 0.264, 0.687)`; closest = `(0.047, 0.266, 0.687)` (`d = 0.0030`).


## 4. Graph Spectral Dimension & Holographic Bridge Efficiency

| Graph | Family | `n` | Avg deg | `λ₂` | `λ₂ / deg` | `d_s` | Cheeger est |
|---|---|---:|---:|---:|---:|---:|---:|
| 1D Ring C_27 | Spatial | 27 | 2.00 | 0.054 | 0.027 | 1.189 | 0.154 |
| 2D Torus 4x4 (16) | Spatial | 16 | 4.00 | 2.000 | 0.500 | 1.564 | 1.000 |
| 3D Torus 3x3x3 (27) | Spatial | 27 | 6.00 | 3.000 | 0.500 | 1.650 | 2.154 |
| 4D Hypercube Q_4 (16) | High-D | 16 | 4.00 | 2.000 | 0.500 | 1.564 | 1.000 |
| 5D Hypercube Q_5 (32) | High-D | 32 | 5.00 | 2.000 | 0.400 | 1.629 | 1.000 |
| Binary Tree (15) | Hyperbolic | 15 | 1.87 | 0.097 | 0.052 | 1.048 | 0.143 |
| Prime Resonance (16) | Prime | 16 | 4.12 | 0.756 | 0.183 | 1.444 | 1.000 |
| Prime Resonance (24) | Prime | 24 | 4.00 | 0.369 | 0.092 | 1.425 | 0.667 |
| Complete K_16 | Complete | 16 | 15.00 | 16.000 | 1.067 | 1.724 | 8.000 |
| 4-Reg Expander #111 (16) | Expander | 16 | 4.00 | 1.748 | 0.437 | 1.562 | 1.250 |

## 5. Blind `2×2` Yang–Baxter Discovery (No Hardcoding)

- Grid points checked: `27240`; raw hits (`< 0.08`): `2575`; deduplicated refined solutions (`< 1e-10`): **`29`**
- **Rediscovered continuous Jones–Temperley–Lieb law:** `cos θ = 1 / (2 sin(δ / 2))` for `δ ∈ (π/3, π]`, max residual **`2.44e-15`**

| `cos θ` | `δ / π` | `yb_err` | `||[σ₁, σ₂]||` | Classification |
|---:|---:|---:|---:|---|
| 0.50000 | 1.00000 | 3.24e-16 | 2.449 | SU(2)_1 / Semion-like |
| 0.50299 | 0.93056 | 1.59e-15 | 2.430 | Non-Abelian YB branch |
| 0.50566 | 0.90468 | 1.39e-16 | 2.413 | Non-Abelian YB branch |
| 0.51129 | 0.86595 | 2.81e-15 | 2.377 | Non-Abelian YB branch |
| 0.51691 | 0.83673 | 2.86e-15 | 2.342 | Non-Abelian YB branch |
| 0.52250 | 0.81250 | 4.47e-15 | 2.308 | Non-Abelian YB branch |
| 0.53361 | 0.77283 | 2.03e-15 | 2.241 | Non-Abelian YB branch |
| 0.54464 | 0.74046 | 6.49e-15 | 2.178 | Non-Abelian YB branch |
| 0.55557 | 0.71283 | 7.87e-15 | 2.117 | Non-Abelian YB branch |
| 0.56641 | 0.68863 | 4.73e-15 | 2.058 | Non-Abelian YB branch |
| 0.57715 | 0.66706 | 1.61e-15 | 2.001 | Non-Abelian YB branch |
| 0.59307 | 0.63851 | 2.95e-15 | 1.920 | Non-Abelian YB branch |
| 0.60876 | 0.61355 | 6.39e-15 | 1.843 | Non-Abelian YB branch |
| 0.62422 | 0.59140 | 4.22e-15 | 1.770 | Non-Abelian YB branch |
| 0.64446 | 0.56535 | 7.41e-16 | 1.678 | Non-Abelian YB branch |
| 0.66425 | 0.54252 | 1.30e-15 | 1.591 | Non-Abelian YB branch |

## 6. Composite vs. Prime Frequencies & Partial Dimensionality

| Basis | Kind | `max L1` | Exact zero locks (`Δ=0`) | Min nonzero `Δ` | Indep. dim |
|---|---|---:|---:|---:|---:|
| 3D Primes | prime | 14 | **0** | 1.242e-2 | 3 |
| Composite 6=2*3 | composite | 12 | **4** | 4.683e-3 | 3 |
| Prime Power 4=2^2 | composite | 12 | **4** | 1.129e-2 | 3 |
| Prime Power 9=3^2 | composite | 12 | **4** | 1.242e-2 | 3 |
| 4th Prime 7 | prime | 12 | **0** | 4.166e-4 | 4 |
| Transcendental pi | irrational | 12 | **0** | 2.149e-3 | 4 |
| Golden Ratio phi | irrational | 12 | **0** | 1.214e-3 | 4 |

Grassberger–Procaccia correlation dimension `d_corr(λ)` as 4th mode turns on (`λ = 0 → 1`):

| `λ` | Analytic Rényi-2 `D₂(λ)` | Prime `7` `d_corr` | Composite `6` `d_corr` |
|---:|---:|---:|---:|
| 0.00 | 3.000 | **3.531** | 3.531 |
| 0.15 | 3.283 | **3.541** | 3.485 |
| 0.30 | 3.524 | **3.845** | 3.348 |
| 0.50 | 3.769 | **4.788** | 3.567 |
| 0.75 | 3.947 | **4.497** | 3.415 |
| 1.00 | 4.000 | **4.504** | 3.346 |

Prime-gas fractional dimension crossings: `D₂ = 4` at `β = 2.026`, `D₂ = 3` at `β = 2.425`, `D₂ = 9/4` at `β = 3.064`.


## 7. Dynamical 64-Prime Freeze-Out (Honest Sensitivity Test)

| `α` | Closest `H_quench*` to `R = 5.39` | `|d ln R / d ln H|` |
|---:|---:|---:|
| 0.5 | 8.020e-2 | 2.599 |
| 1.0 | 6.748e-3 | 1.203 |
| 1.5 | 8.577e-4 | 0.594 |
| 2.0 | 7.217e-5 | 0.484 |

## Figures

- `figures/fig1_prime_resonance_frontier.svg`
- `figures/fig2_s8_translation_spectrum.svg`
- `figures/fig3_crust_partition_landscape.svg`
- `figures/fig4_yang_baxter_landscape.svg`
- `figures/fig5_partial_dim_composite_vs_prime.svg`
- `figures/fig6_dynamical_freezeout.svg`
