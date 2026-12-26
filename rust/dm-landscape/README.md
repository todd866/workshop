# `dm-landscape` — Multi-Architecture Dark-Matter & Patch-Topology Discovery Engine

Pure-`std`, zero-dependency parallel Rust engine (`std::thread::scope`) testing **seven** independent discovery tracks with **zero hand-coded scorecards**.

Formal Lean 4 bridges:
- [`TransientDimensionAndPatches.lean`](../../lean/dimensional-unification/DimensionalUnification/Hangs/TransientDimensionAndPatches.lean)
- [`ShellLensingAndRelaxation.lean`](../../lean/dimensional-unification/DimensionalUnification/Hangs/ShellLensingAndRelaxation.lean)
- [`RadialAccelerationAndSeam.lean`](../../lean/dimensional-unification/DimensionalUnification/Hangs/RadialAccelerationAndSeam.lean)

## Discovery Tracks

1. **`src/transient_dim.rs`:** Off-prime `ln(6 + δ)` correlation dimension `D_eff(δ, T)` and 4-law synchronization test.
2. **`src/scaling_tournament.rs`:** Automated 8-mechanism tournament graded strictly by z-scores against SPARC (`α_DM = 0.520 ± 0.012`, `D_rad = 1.95 ± 0.03`).
3. **`src/bullet_architectures.rs`:** 6-architecture Bullet Cluster collision tournament with hysteresis-lag wake and Hybrid A+B Pareto sweeps.
4. **`src/patch_alignment.rs`:** 5-mechanism Maier–Saupe 3D patch-orientation phase simulation (`N = 128`).
5. **`src/sparc_real_test.rs`:** Real Lelli+ (2016) 175-galaxy SPARC morphology/symmetry split (`T ≤ 5` vs `T ≥ 8`, `Q = 1` vs `Q ≥ 2`) with 1,000-resample bootstrap errors + 4-model `V_flat` comparison.
6. **`src/shell_lensing_2d.rs`:** Full `80 × 48` 2D Bullet Cluster convergence maps (`κ(x, y)`), aperture `M_lens / M_gas`, peak offsets, and quadrupole ellipticities.
7. **`src/patch_halo_3d.rs`:** 512-patch 3D spatial halo with radius-dependent orbital precession `Ω(r) = v_c / r` and local Maier–Saupe coupling across inner/mid/outer shells.
8. **`src/sparc_rar_full.rs`:** Full 3,391-point real SPARC `MassModels` Radial Acceleration Relation (high-`g` core vs. low-`g` 2D test of `f_bulk`).
9. **`src/patch_merger_2048.rs`:** 2,048-patch 3D spatial halo sweep + coherent tidal merger alignment kick & half-life relaxation measurement.

## Reproduce

```sh
cargo test --manifest-path rust/Cargo.toml -p dm-landscape
cargo run --release --manifest-path rust/Cargo.toml -p dm-landscape -- --out-dir rust/dm-landscape
# Optional: pass a real SPARC_Lelli2016c.mrt table
cargo run --release --manifest-path rust/Cargo.toml -p dm-landscape -- --sparc-mrt PATH/TO/SPARC_Lelli2016c.mrt --out-dir rust/dm-landscape
```
