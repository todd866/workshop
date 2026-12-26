# `non3d-physics` — Non-3D Physics Lab

Pure-`std`, zero-dependency Rust simulation lab formalizing and testing **four non-3D physics sectors beyond dark matter** through the emergent-spacetime, high-dimensional-oscillatory-fold ontology.

Companion crate for dark matter: [`../dark-substrate/`](../dark-substrate/README.md).
Formal Lean 4 bridges: [`Non3DPhysics.lean`](../../lean/dimensional-unification/DimensionalUnification/Hangs/Non3DPhysics.lean), [`QuantumSecondLaw.lean`](../../lean/dimensional-unification/DimensionalUnification/Hangs/QuantumSecondLaw.lean), and [`PageCurveFold.lean`](../../lean/dimensional-unification/DimensionalUnification/Hangs/PageCurveFold.lean).

## Dimensional Census & Results

See [`RESULTS.md`](RESULTS.md) and [`results.json`](results.json) for full tables and numbers.

| Sector | Module | Effective Dim | Key Verified Output | Warrant Status |
|---|---|---|---|---|
| **Neutrinos** | `src/neutrinos.rs` | `>3D` reversible flight | NuFIT 5.2 PMNS unitarity `2.61e-16`; coherent `S = 1.67e-16` vs. partial 3D decoherence `S = 0.706` nats; `(m_ν/m_e)² ≈ 9.57e-15` | **THEOREM + WITNESS** (masses/angles `NOT DERIVED`) |
| **Bell/CHSH** | `src/bell_non3d.rs` | `>3D` undivided state | Exhaustive 16-state 3D LHV max `2.0` vs. singlet `2.828427` (`2√2`), zero signaling (`0.0e0`), `v_crit = 0.707` | **THEOREM + EXACT WITNESS** |
| **Vacuum energy** | `src/vacuum_horizon.rs` | `2D` horizon area cap | Replaces 3D `(R_H/ℓ_P)³ ≈ 10¹⁸².⁸` with 2D `π(R_H/ℓ_P)² ≈ 10¹²².⁴`; gap drops from **`+122.9`** to **`+0.16` dec** (`1.46× ρ_obs`) | **THEOREM + SCALE CHECK** (`Ω_Λ`, `w₀–wₐ` `NOT DERIVED`) |
| **Anyons** | `src/anyon_2d.rs` | `2D` topological plane | Fibonacci anyons: Yang–Baxter err `2.54e-16`, `‖σ₁² - I‖ = 2.236`, `‖[σ₁, σ₂]‖ = 1.799` | **THEOREM + EXACT WITNESS** |
| **Quantum 2nd law** | `src/quantum_second_law.rs` | `4D` joint `S ⊗ B` unitary | Exact 4×4 partial-SWAP Reeb–Wolf balance (`n = 25`), dephasing curve to Shannon, `Q(τ) = Q_min + κ/τ` | **THEOREM + EXACT WITNESS** (`κ` `NOT DERIVED`) |
| **Page curve fold** | `src/page_curve.rs` | `ℂ¹⁰²⁴` pure-state cut | `12` Haar-random `N = 10` qubit states vs. Page 1993 exact formula, Hawking shadow & linear recovery | **THEOREM + EXACT WITNESS** (islands `NOT DERIVED`) |

## Archival Figures

- [`figures/fig1_neutrino_non3d.svg`](figures/fig1_neutrino_non3d.svg)
- [`figures/fig2_bell_chsh_non3d.svg`](figures/fig2_bell_chsh_non3d.svg)
- [`figures/fig3_vacuum_horizon_cap.svg`](figures/fig3_vacuum_horizon_cap.svg)
- [`figures/fig4_anyon_2d_braiding.svg`](figures/fig4_anyon_2d_braiding.svg)
- [`figures/fig5_quantum_second_law.svg`](figures/fig5_quantum_second_law.svg)
- [`figures/fig6_page_curve_fold.svg`](figures/fig6_page_curve_fold.svg)

## Reproduce

```sh
cargo test --manifest-path rust/Cargo.toml -p non3d-physics
cargo run --release --manifest-path rust/Cargo.toml -p non3d-physics -- --out-dir rust/non3d-physics
```
