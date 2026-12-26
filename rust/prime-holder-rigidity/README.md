# `prime-holder-rigidity`

Pure-`std` numerical companion to
[`PrimeHolderRigidity.lean`](../../lean/dimensional-unification/DimensionalUnification/Hangs/PrimeHolderRigidity.lean),
advancing Roadmap Win #2 (`PrimeMixtures`).

## Experiments

1. **`mixture_dephasing.rs`** — Time-averaged coherence `⟨|∑ w_p e^{i t ln p}|²⟩` across `k ∈ {1, 2, 3, 5, 8, 12}` prime mixtures verifying exact convergence to Parseval purity `∑ w_p²`.
2. **`holder_purification.rs`** — Coherence-driven replicator dynamics across `64` holders and `16` primes, sweeping mixing noise `η ∈ {0.0, 0.05, 0.15, 0.40}`.
3. **`record_axis_spectrum.rs`** — Correlation-matrix spectrum comparing `m` independent prime generators against composite substitution (`θ_comp = θ_0 + θ_1`).

## Reproduce

```bash
cargo test --manifest-path rust/Cargo.toml -p prime-holder-rigidity
cargo run --release --manifest-path rust/Cargo.toml -p prime-holder-rigidity -- --out-dir rust/prime-holder-rigidity
```
