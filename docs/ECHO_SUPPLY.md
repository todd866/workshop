# Can a defence pay for its own renewal and still displace memory?

Two effects separate when protective activity and phase memory draw on the same local supply. Continuous interference requires reliable internal reports. A brief shortage can erase a previously stable memory even when the defence cannot sustain that interference.

## Two writes at one site

Keep the [recruitment rule](ECHO_CLAIM.md). With activity fraction m and report reliability c, each site requests an active write with probability

    F = (m + V(cm))/2,     V(u) = 3u²−2u³.

A phase write is always requested. Each site has one slot with probability d and two otherwise. When two requests compete for one slot, a fair coin decides. An unserved activity flag lapses. An unserved phase redraws uniformly. Slots and arbitration are independent across sites. Inactive flags do not need a write. The model charges successful renewal writes and leaves sampling, arbitration and passive decay unpriced.

In the independent population limit let b be the [five-phase bias](ECHO_SPACING.md). Each round has the same expected fraction x of denials for each process. Joint outcomes at a site can be dependent. Each update reads independent samples from the respective population.

    x = dF/2,     m′ = F−x,     b′ = 2(1−x)b(6+3b−4b²)/13.

The expected served writes per site are 1+F−2x, at most the mean supply 2−d. At fixed x,

    104(b−b′) = b[(1−x)(8b−3)² + 105x−1].

Thus x > 1/105 forces geometric decay. At equality a positive fixed point remains at 3/8. Below the threshold an upper positive fixed point exists.

## How reliable must reports be?

Define t as the unique root in (3/4,4/5) of 105t²(4t−3) = 2. The left side increases across the interval and crosses 2. Set

    c* = 1/[6t(1−t)] ≈ 0.90930304.

**Necessity for sustained interference.** The shared budget gives 2(x+m′−m) = V(cm)−m. For u = cm use

    t²(4t−3) − [V(u)−6t(1−t)u] = (u−t)²(2u+4t−3).

If c ≤ c*, then 6t(1−t)u ≤ m. Therefore x+m′−m ≤ 1/105. Summing over T rounds bounds the average denial rate by 1/105 + m₀/T even if scarcity varies. Any stationary activity level has x ≤ 1/105.

**Sufficiency.** For c > c*, choose m₀ = 6t²(1−t), about 0.834. At c* the surplus F−m₀ equals 1/105. At larger c it strictly increases by monotonicity of V. Choose d = 2(F−m₀)/F at m₀. This lies between zero and one since m₀ > 1/2 and F ≤ 1. It holds activity fixed while denying more than 1/105 of phase writes. From three exposures, m = 7/8 exceeds m₀. The same d keeps m at least m₀ by monotonicity and therefore still forces decay.

The result concerns the existence of a sustained denial rate above the threshold. It does not classify all paths to memory loss. A concrete open regime uses c = 0.95 and d = 0.06. At m = 0.8 the next activity exceeds 0.8 and denials exceed 1/105, both strictly. These inequalities persist nearby.

## Two scarce rounds can do lasting damage

At c = 0.9 start with an established memory b = 1/2 and newly recruited m = 7/8. Give every site one slot for two rounds. Bias falls to 0.280160 and then 0.226061. Restore two slots everywhere. The [unobstructed reader](ECHO_SPACING.md) now tends to zero because bias crossed below 1/4. With two slots throughout it stays at 1/2. No continuing resource shortage is needed.

## Finite test with a new cue after withdrawal

In a separate test start from three exposures and withdraw for 1,200 updates. Write a fresh unanimous phase and continue for 500 more updates. Use the same supply distribution throughout. At 100,000 sites the following are averages of 100 trajectories per setting.

| Report reliability | One-slot probability | Active before new cue | Final mean bias | Largest-count accuracy |
|---:|---:|---:|---:|---:|
| 90% | 6% | 0% | 0.5003 | 100% |
| 95% | 0% | 98.97% | 0.5000 | 100% |
| 95% | 6% | 85.28% | −0.0005 | 13% |
| 95% | 100% | 0% | 0.5001 | 100% |

Abundance lets both writes succeed. Persistent scarcity suppresses the defence before the new cue arrives. Intermediate scarcity lets protective activity survive while the new cue fades. Chance is 20% and finite samples fluctuate. These trials do not demonstrate below-chance performance or a universal biological threshold. At 1,000 sites the intermediate case retained 58% accuracy. Fixed finite activity populations can eventually die out.

[Lean](../lean/mathlib/Unification/Signalling/EchoSupply.lean) checks the ledger, peak identity, phase drift identity and one-step budget inequality. The sharpness construction, summation and dynamics above are analytical. Run `lake build Unification.Signalling.EchoSupply` in lean/mathlib. The [check](../checks/verify_echo_supply.py) brackets the root using rational arithmetic, verifies the open example and two-round shock, and samples 800 trajectories. Run `python3 -B checks/verify_echo_supply.py` at repository root using CPython 3.12.3, seed 11948.
