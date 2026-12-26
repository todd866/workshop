# `ninefourths-seam`

Pure-`std` numerical companion to
[`AnchorMetricGravitySeam.lean`](../../lean/dimensional-unification/DimensionalUnification/Hangs/AnchorMetricGravitySeam.lean),
closing Roadmap Win #3 (anchor-network ticks → link-metric entanglement deficit → `n^(9/4)` record bottleneck).

## Experiments

1. **`anchor_graph.rs`** — `10 × 10 × 10` (`1,000`-site) `LocalAnchorNetwork` lattice solver:
   - Periodic BC verifies exact discrete graph-Ricci conservation (`|∑_v (L φ)_v| < 1e-10`) and positive differential link flux.
   - Dirichlet BC extracts the exterior radial potential `φ(r)`, `1/r` fit `R²`, and relative proper-time shift `Δτ / τ_∞`.
2. **`entanglement_deficit.rs`** — Verifies strict capacity ordering `n² < n^(9/4) < n³` across `n ∈ [2, 4096]` and exact binding of `entDeficit` to `S10` `deltaArea = 4 ln 2 ħ G b k`.
3. **`k41_record_bridge.rs`** — Sweeps `(m, d) ∈ {2,3,4}²` to confirm unique `9/4` intersection at `(3, 3)` and quantifies `ModeDictionary` mismatch across `Re ∈ [10², 10⁸]`.

## Reproduce

```bash
cargo test --manifest-path rust/Cargo.toml -p ninefourths-seam
cargo run --release --manifest-path rust/Cargo.toml -p ninefourths-seam -- --out-dir rust/ninefourths-seam
```

Outputs: `results.json`, `RESULTS.md`, and 3 SVGs under `figures/`.
