# `dark-substrate` — Dark Matter as 2D Collapsed Substrate

Pure-`std`, zero-dependency Rust simulation suite testing two candidate realizations of dark matter
as a 2D collapsed substrate — plus a Hybrid A+B model — honestly against Newtonian baryons and 3D
NFW cold dark matter.

## Candidate Regimes

- **Regime A (compact 2D-collapsed pockets):** collisionless horizon-collapsed pockets with zero EM
  coupling, normalized to the Planck-era dark-to-visible ratio `0.264 / 0.049`.
- **Regime B (extended 2D-pinned flux transition):** screened logarithmic-potential transition
  `g_obs = g_N / (1 - exp(-sqrt(g_N / a_0)))` bridging 3D Newtonian acceleration (`g_N >> a_0`) to
  2D harmonic scaling (`g_N << a_0`).
- **Hybrid A+B:** combines collisionless 2D pockets with an extended 2D-pinned flux transition.

## Experiments & Results

See [`RESULTS.md`](RESULTS.md) and [`results.json`](results.json) for full numerical output.

| Experiment | Module | Key Finding |
|---|---|---|
| 1. Rotation curves & BTFR | `src/pinned_flux.rs` | MW outer slope (`20–40 kpc`): Newton `-0.407`, NFW `-0.005`, Pinned2D `-0.005`, Pockets2D `0.066`. BTFR slope (`10^8–10^12 M_sun`): Pinned2D `0.258` (`R² = 0.9995`), Pockets2D `0.510` (`FAIL`). |
| 2. Wave-refraction lensing | `src/lensing.rs` | RK4 `Point3D` agrees with `4GM/(c²b)` to `0.003%`. A single flat 2D sheet yields ellipticity `0.650` (breaks isotropy); a 32-orientation ensemble cancels to `3.37e-16`. |
| 3. Bullet Cluster (`N = 320`) | `src/bullet_cluster.rs` | Seed `0x2DC011AB5E`, `1:3` mass ratio, Velocity-Verlet (`0.032%` no-drag energy drift). Regime A peak offset `754.5 kpc`; pure baryon-sourced Regime B gives `0.0 kpc` (`KILL`). |
| 4. Three-phase simplex | `src/substrate_phase.rs` | Calibrated illustrative simplex `p_3D + q_2D + f_bulk = 1` at `p_max = 0.049` gives `q_2D = 0.285`, `q_2D / p_3D = 5.82`. **Not a first-principles derivation.** |
| 5. Solar-System screening | `src/kill_battery.rs` | At Saturn (`9.58 AU`, Cassini `< 2.3e-5`): screened Pinned2D `0.00e0` (`PASS`); naive unscreened `g_N + sqrt(g_N a_0)` gives `1.36e-3` (`KILL`). |
| 6. High-D prime-oscillator fold | `src/oscillator_fold.rs` | Live 64-prime symplectic Stormer–Verlet run coupled to `Q_ST`: `|ΔH/H₀| = 1.87e-4`, monotonic fold-clock slowdown with cut dim `d = 1..4`. Exact prime-gas (`p ≤ 200k` + PNT tail) crosses `5.39` at `β_* = 1.1059` (`K=3`), `1.0877` (`K=4`) *(calibrated)*. |
| 7. Cosmic-horizon pinning scale | `src/horizon_hybrid.rs` | Parameter-free `a_H(0) = c H₀/(2π) = 1.042e-10 m s⁻²` (`0.87× a₀`): Hybrid A+B hits BTFR `0.259` (`R² = 0.9994`), Bullet `754.5 kpc`, Saturn `0.00e0` (`PASS`), and predicts `v_flat(z=2)/v_flat(0) = 1.320×` (`+0.121 dex` vs fixed-`a₀` MOND). |
| 8. Misaligned matter bifurcation | `src/partial_alignment.rs` | Single isotropic `S^{D-1}` substrate (`d_crust = 4`) bifurcates at `D = 24, α_crit = 0.266` into `1,678` dark / `305` baryon / `17` grazing; bulk overlap tracks `1/(D-4)` (`0.1263 → 0.0167`); fixed `α = 0.25` drives `N_dark/N_bar` from `0.57` (`D=12`) to `999` (`D=64`). |
| 9. External Field Effect (UDGs) | `src/external_field_effect.rs` | Parameter-free `a_H(0)` suppresses group-embedded DF2/DF4 toward Newtonian vs. isolated DF2 twin, and flags Dragonfly 44 as a live `>2σ` tension probe constraining hybrid fraction `f < 1`. |

## Honest Warrant Boundary

> **Not derived:** Neither Regime A, Regime B, nor Hybrid A+B derives the cosmic dark-matter
> abundance `Ω_c h² ≈ 0.12`, the CMB acoustic peak ratios, or the exact freeze-out parameter
> `β_freeze` from first principles. Both the three-phase simplex ratio and `β_*` are calibrated
> models; `a_H(z) = c H(z)/(2π)` is parameter-free and yields a falsifiable high-`z` BTFR test.

## Formal Lean 4 Bridges

Analytic results connecting 2D harmonic logarithmic potentials, Keplerian falloff, BTFR fourth-power
scaling, three-phase simplex ratios, additive horizon room (`modeRoom`, `newtonG`), universal
crust/off-crust coupling, fold overflow, fold-clock slowdown, and `a_H(z)` scaling live in:

- [`lean/dimensional-unification/DimensionalUnification/Hangs/CollapsedSubstrate2D.lean`](../../lean/dimensional-unification/DimensionalUnification/Hangs/CollapsedSubstrate2D.lean)
- [`lean/dimensional-unification/DimensionalUnification/Hangs/FoldEmergentDarkMatter.lean`](../../lean/dimensional-unification/DimensionalUnification/Hangs/FoldEmergentDarkMatter.lean)
- [`lean/dimensional-unification/DimensionalUnification/Hangs/MisalignedMatter.lean`](../../lean/dimensional-unification/DimensionalUnification/Hangs/MisalignedMatter.lean)
- [`lean/dimensional-unification/DimensionalUnification/Hangs/ExternalFieldEffect.lean`](../../lean/dimensional-unification/DimensionalUnification/Hangs/ExternalFieldEffect.lean)

## Archival Figures

- [`figures/fig1_rotation_curves_rar.svg`](figures/fig1_rotation_curves_rar.svg)
- [`figures/fig2_lensing_deflection.svg`](figures/fig2_lensing_deflection.svg)
- [`figures/fig3_bullet_cluster.svg`](figures/fig3_bullet_cluster.svg)
- [`figures/fig4_three_phase_diagram.svg`](figures/fig4_three_phase_diagram.svg)
- [`figures/fig5_oscillator_fold_emergence.svg`](figures/fig5_oscillator_fold_emergence.svg)
- [`figures/fig6_hybrid_redshift_prediction.svg`](figures/fig6_hybrid_redshift_prediction.svg)
- [`figures/fig7_misaligned_matter_bifurcation.svg`](figures/fig7_misaligned_matter_bifurcation.svg)
- [`figures/fig8_external_field_effect.svg`](figures/fig8_external_field_effect.svg)

## Reproduce

```sh
cargo test --manifest-path rust/Cargo.toml -p dark-substrate
cargo run --release --manifest-path rust/Cargo.toml -p dark-substrate -- --out-dir rust/dark-substrate
```
