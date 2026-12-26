# `goldilocks-cascade`

Pure-`std` numerical companion to
[`GoldilocksCascade.lean`](../../lean/dimensional-unification/DimensionalUnification/Hangs/GoldilocksCascade.lean).

## Reproduce

```bash
cargo test --manifest-path rust/Cargo.toml -p goldilocks-cascade
cargo run --release --manifest-path rust/Cargo.toml -p goldilocks-cascade -- --out-dir rust/goldilocks-cascade
```
