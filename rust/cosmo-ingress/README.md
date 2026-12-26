# `cosmo-ingress`

Pure-`std` numerical companion to
[`CosmologicalIngress.lean`](../../lean/dimensional-unification/DimensionalUnification/Hangs/CosmologicalIngress.lean).

## Reproduce

```bash
cargo test --manifest-path rust/Cargo.toml -p cosmo-ingress
cargo run --release --manifest-path rust/Cargo.toml -p cosmo-ingress -- --out-dir rust/cosmo-ingress
```
