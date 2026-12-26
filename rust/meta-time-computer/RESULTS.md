# Programmable Meta-Time & Reversible Hysteresis Computer

## 1. 12-Bit (`4,096`-State) Reversible Fredkin/Toffoli Circuit

- Max Shannon entropy drift: `0.00e0` nats

| `N_rev` | Fidelity | Entropy Drift | 1-bit `ln 2` | 4-bit `4 ln 2` |
|---:|---:|---:|---:|---:|
| 1 | 1.000000 | 0.00e0 | 0.6931 | 2.7726 |
| 8 | 1.000000 | 0.00e0 | 0.6931 | 2.7726 |
| 64 | 1.000000 | 0.00e0 | 0.6931 | 2.7726 |
| 512 | 1.000000 | 0.00e0 | 0.6931 | 2.7726 |
| 4096 | 1.000000 | 0.00e0 | 0.6931 | 2.7726 |

## 2. 64-Latch Coupled Hysteresis Memory

- Hysteresis loop area: **`3.0950`**
- Path-history separation at `h = 0`: **`64/64` (`100.0%`)**
- 12-latch branch capacity: **`4096`**

## 3. Entangled Anchor Tick Dilation

| `N_rev` | `f_anchor` | `τ / τ_0` | Ops per `ln 2` |
|---:|---:|---:|---:|
| 1 | 0.500000 | 2.0 | 1.4 |
| 8 | 0.111111 | 9.0 | 11.5 |
| 64 | 0.015385 | 65.0 | 92.3 |
| 256 | 0.003891 | 257.0 | 369.3 |
| 1024 | 0.000976 | 1025.0 | 1477.3 |

## 4. Compiled Reversible Hysteresis Gate-Depth Scaling (`4,096` States)

- Max entropy drift across all compiled programs: `0.00e0` nats

| Depth `d` | Roundtrip OK | Unique | Drift | Ops per `ln 2` | Distinct (`L=4`) |
|---:|---:|---:|---:|---:|---:|
| 8 | 4096/4096 | 4096 | 0.00e0 | 11.5 | 16 |
| 32 | 4096/4096 | 4096 | 0.00e0 | 46.2 | 16 |
| 128 | 4096/4096 | 4096 | 0.00e0 | 184.7 | 16 |
| 512 | 4096/4096 | 4096 | 0.00e0 | 738.7 | 16 |
| 2048 | 4096/4096 | 4096 | 0.00e0 | 2954.6 | 16 |

| Latches `L` | Expected `2^L` | Distinct Perms | All Bijective |
|---:|---:|---:|---|
| 1 | 2 | 2 | `true` |
| 2 | 4 | 4 | `true` |
| 4 | 16 | 16 | `true` |
| 6 | 64 | 64 | `true` |
| 8 | 256 | 256 | `true` |
