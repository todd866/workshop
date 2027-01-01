# How often can a finite reserve support a reader?

A reader that saves resources on average can eventually exhaust every finite reserve. In a balanced [two-party exchange](ECHO_REBOUND.md), a policy that waits for a full reserve can keep operating indefinitely. At the smallest capacity that can fund a risky read, its long-run expected reading frequency is optimal among policies that guarantee solvency.

## An exchange that supplies its own feedback

Start each round with one unit on each side. A fair independent draw determines the first transfer. The next returns the same unit. Prepare one route before each event. Every miss costs L from a separate reserve. Reading the boundary stock costs F per round, including any overhead for the pair. Independently, the reader confuses empty with full with probability e, where 0 < e ≤ 1/2.

The comparison assumes the first settlement is hidden until the end of the round. A blind controller can preselect two routes. Repeating one route guarantees exactly one miss. Choosing opposite routes gives either zero or two with equal probability. Both average one miss. A reader prepares the first route blind and uses its reading to prepare the return.

**Control.** If the first match or miss is available immediately, the controller knows which way the unit went from that bit and its own action. It can always prepare the return correctly. Its expected miss cost is L/2. This beats a separate noisy stock reader at any positive fee if remembering and using the bit is free. The [fading mark model](ECHO_RECEIPT.md) charges for retaining that outcome and compares all sixteen binary codes.

## A finite reserve

Let L and F be positive integers. Replenish by L+1 at settlement, pay all costs, then export any excess over capacity C. A negative balance ends operation. One extra unit fixes the scale of passive recovery. The replenishment comes from outside the conserved pair.

| Reader misses | Probability | Change before capacity limit |
|---:|---:|---:|
| 0 | (1−e)/2 | L+1−F |
| 1 | 1/2 | 1−F |
| 2 | e/2 | 1−F−L |

The expected extra surplus over repeating a route is (1/2−e)L−F. It can be positive. Yet each double miss drains T = L+F−1. For any finite C choose k with kT > C. Each disjoint block of k continuous reads has probability (e/2)ᵏ of all double misses. Survival through m blocks is at most (1−(e/2)ᵏ)ᵐ, which tends to zero. This conclusion uses independent errors.

## When intermittent reading is optimal

Assume 1 ≤ F ≤ L+1. A read is safe against all outcomes exactly at balance at least T. At capacity C = T this requires a full reserve. From full, a read reduces the balance by 0, F−1 or T, with mean deficit d/2 where d = F−1+eT. Any blind round adds at most one unit in expectation after clipping.

Write A for the expected number of reads over n rounds, b for the initial balance and B for the expected final balance. Conditioning on the action and summing the one-round inequality gives

    (2+d) A ≤ 2n + 2(b−B).

Read when full and repeat a route otherwise. This attains equality because every blind round restores exactly one unit. As the balance stays bounded, the largest sustainable limiting expected fraction is 2/(2+d). When the reader has positive expected extra surplus this also maximises long-run expected exports among these safe policies. The reserve contributes only a bounded endpoint term. This argument assumes no credit, no separate observation of the first outcome and no alternative investment.

## Example

With L = 10, F = 2, e = 0.1 and C = 11, the reader earns two extra units per use on average before clipping. A double miss from full leaves exactly zero, so it can be survived. From any lower balance it ends operation. Propagating the exact surviving balance distribution from full gives a 1.88% probability of surviving 100 rounds of continuous reading.

The intermittent policy reads on a limiting fraction 20/41 and exports 81/41 units per round on average, versus one for the fixed route. These are model resource units. No energetic calibration or biological measurement enters.

[Lean](../lean/mathlib/Unification/Signalling/EchoReserve.lean) checks the route identities, threshold, depletion arithmetic, drift, deficit and accumulation of the occupancy bound. The independence, limiting and export arguments are on paper. The [exact checker](../checks/verify_echo_reserve.py) compares finite-horizon safe decisions and verifies stationary balance for 27 parameter triples.

```sh
python3 -B checks/verify_echo_reserve.py
cd lean/mathlib
lake build Unification.Signalling.EchoReserve
```
