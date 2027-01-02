# How little sampling makes a receiver worthwhile?

Replace the [assumed detector](TRANSFER_COPIES.md) by an inventory of six slots, x of them full, with x between two and six. A probe reads a uniformly chosen remaining slot for five score units. Each member samples independently. Keep the [scarcity model](TRANSFER_SCARCITY.md) at mean fee 2338.05. Members can share, refuse the fourth clockwise contact, or pay to probe again. We charge per observation and assume free memory and control.

## A profitable guess comes before certainty

| Best net advantage over blind behaviour | Schedule A | Schedule B |
|---|---:|---:|
| Exactly three probes | −3.25 | −3.06 |
| Up to three probes | 4.07 | 4.25 |
| Exactly four probes | 17.69 | 19.62 |
| Exactly six probes | 89.75 | 92.64 |
| Optimal stopping | 96.76 | 99.65 |

Scores are 22 F divided by 8.98, less five times expected probes per member. With at most two probes, doing nothing is optimal. At depth three, share on the first full slot and refuse after three empty slots. This can still refuse at stock three. Fixed sample counts one through six with replacement all lose. Independently shuffling fee burdens removes the gain from stock information, since the best gross score is then zero even with full information.

The unrestricted optimum shares on the third full slot and refuses on the fourth empty slot. It needs 4.5983 probes on average. Every earlier prefix on this path remains compatible with stocks two and three. The fourth empty proves stock two. The third full rules it out.

## Certificate against all adaptive trees

Let u(x) be the refusal probability at stock x and V(u) the gross score. For both schedules the 32 deterministic stock rules satisfy

    V(perfect) − V(u) ≥ 119 (1 − u(2)) + 25 u(3),

where perfect refuses only at two. The quadratic V is convex in each coordinate separately. Moving each coordinate of V plus the affine error penalty to its better endpoint extends the inequality to every probability vector. The coefficients certify the comparison after scoring the rules. They do not enter the exchange payoffs.

At a given ordered prefix let P(x) be its probability conditional on stock x and m its prior probability. In the lower bound on loss, sharing costs 119 P(2) and refusal costs 25 P(3). Probing costs 5m plus the two child losses. These are unconditional contributions, so no posterior division is needed. Set the bound to zero at resolved or impossible histories. At each ambiguous prefix the cost of continuing to certainty is strictly below both stopping penalties. The perfect policy attains the bound because it makes no errors. This certifies optimality even when rules use order. It does not explain how selection crosses the initial two-probe barrier.

The [acquisition barrier](TRANSFER_VALLEY.md) measures the loss along a path of local edits.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferSlots.lean) checks the ambiguity and refusal conditions and lifts local inequalities to a lower bound for arbitrary finite decision trees. The [exact checker](../checks/verify_transfer_slots.py) checks the numerical certificate, all trees through depth three, and fixed count rules through six draws. Uniform sampling makes order conditional on count independent of stock. For a fixed horizon, any use of order therefore mixes count rules and cannot improve their best score by separate convexity in stock and convexity of the [positive definite quadratic](TRANSFER_REPERTOIRE.md). The probability interpretation and optimality argument above are on paper.

    python3 -B checks/verify_transfer_slots.py
    cd lean/mathlib
    lake build Unification.Signalling.TransferSlots

**Thesis.** An economical reader can act on an ambiguous observation because stopping early saves resources. Access to enough distinct observations can later make certainty worth its full cost.
