# `field-cut-area`

Pure-`std` numerical companion to
[`FieldCutAreaBound.lean`](../../lean/dimensional-unification/DimensionalUnification/Hangs/FieldCutAreaBound.lean),
advancing Roadmap Win #1 (`Cut`).

## Experiments

1. **`srednicki_sphere.rs`** — Srednicki (1993) 3D massless scalar radial lattice (`N = 28`, `l <= 90`), verifying `S(R) ≈ c R²` area law vs. volume `R³`.
2. **`modular_vacuum.rs`** — 1D coupled harmonic chain (`N = 24`, cut `L = 12`), verifying `D(ρ ‖ ρ_vac) = ΔK - ΔS = 0` at vacuum and strictly `> 0` for thermal and squeezed excitations.
3. **`dim_cut_scaling.rs`** — 1D critical open chain (`N = 48`) Cardy–Calabrese `S(L) = (c/6) ln(chord) + const` scaling vs. 3D `R²` area law.

## Reproduce

```bash
cargo test --manifest-path rust/Cargo.toml -p field-cut-area
cargo run --release --manifest-path rust/Cargo.toml -p field-cut-area -- --out-dir rust/field-cut-area
```
