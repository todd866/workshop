# `meta-time-computer`

Pure-`std` numerical companion to
[`ProgrammableMetaTime.lean`](../../lean/dimensional-unification/DimensionalUnification/Hangs/ProgrammableMetaTime.lean).

## Experiments

1. **`reversible_register.rs`** — 12-bit (`4,096`-state) Fredkin/Toffoli circuit across depths `N_rev ∈ [1, 4096]`, verifying exact bijection and depth-independent Landauer commit heat.
2. **`hysteresis_memory.rs`** — 64-latch coupled bistable hysteresis network verifying nonzero loop area and full path-history memory separation.
3. **`meta_time_dilation.rs`** — Entangled anchor tick rate `f_anchor = f_sub / (N_rev + 1)` and linear reversible ops per `ln 2` commit.

## Reproduce

```bash
cargo test --manifest-path rust/Cargo.toml -p meta-time-computer
cargo run --release --manifest-path rust/Cargo.toml -p meta-time-computer -- --out-dir rust/meta-time-computer
```
