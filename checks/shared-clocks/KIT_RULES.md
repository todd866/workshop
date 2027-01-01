# When does competition select a shared clock over local prediction?

[Lean](KitRules.lean) · [Exact contest](kit_rules.py) · [Previous two-rule contest](KIT_FORECAST.md) · [Inventory and skew](KIT_RANDOM.md)

A receiver can spend resources on a readiness check or use a recent
outcome to guess when to abstain. In this triangle the former becomes
uninvadable and spreads from any positive frequency above a sharp
founder fraction. Fitness counts net receipts. No clock score enters it.

## Strategies

Each site stores at most one input from each neighbour and immediately
converts two different inputs into a record. Start empty. At each independent
uniform edge, a site provisionally accepts if it has room on that side
and has no applicable refusal. The 16 local tables independently choose
what to refuse at the next incident contact after a solo completion
(first letter) or a paired completion (second letter). N skips neither
side, S the same side, O the opposite side and B both sides. A refusal
expires after that one encounter. NN is greedy, SN the earlier predictor.

HH provisionally accepts whenever it has room. It reads the partner's
provisional willingness and takes only if both are willing. A non-HH
partner acts on its own provisional decision. Two HH sites exchange
one bit each. This assumes willingness is accessible even from a local
table. The receiver bears the cost. We supply this interface.

A paired receipt earns 1/4 and a solo receipt costs its recipient 1/2,
from value one per input and charge 3/2 split among recipients.
The difference from scoring completed kits is bounded by one per site.
Deduct 1/10000 per group contact for a local table other than NN,
or 1/25 for HH, even when idle. These are illustrative overheads.
Add one common unit to every net yield to obtain positive copying
weights. Changing this common offset changes the speed of selection.

## What local memory selects

Against two NN neighbours, SN and ON tie at 37/1089 minus the fee.
The strongest local table is BN at 847669/23310000 after fees.
It pauses once after a solo completion regardless of direction.
The original directional interpretation of SN is therefore insufficient.

With the founder rule below, among partners drawn from NN, SN, ON and BN,
BN beats all other local tables at r = 1/5 and ON does so at r = 3/5.
These comparisons hold separately for every partner pair in that subset.
They make no claim of dominance for arbitrary local partner mixtures.

## Invasion and protection

With probability r form a group by copying one random founder three
times. Otherwise sample three independently from the current frequencies.
Use long-run expected yields, equal group sizes and faithful proportional
copying. Let W(i,jk) be the script's yield including local fees but before
the HH charge. For a local competitor i and random partner pair jk, put

    a = W(HH,jk) − W(i,jk)
    b = W(HH,HH HH) − W(i,ii).

The conditional HH advantage is (1−r)a + rb − 1/25. Averaging over
random partners preserves a uniform lower bound. Every b exceeds 1/25.
The last constraint to become positive is BB against two HH partners,

    a = 7644709/222090000,   b = 22635823/208230000.
    r* = 781740221/10410097500 ≈ 0.07509442.

Below r* a rare BB invades a resident HH population by continuity.
At equality the limiting invasion margin vanishes. Above r* all
2,448 comparisons are strictly positive. Their finite minimum δ is
positive. Each competitor's odds relative to HH multiply by at most
1−δ/2 per copying generation since HH weight is at most two. Hence
HH tends to fixation from every positive share. For r ≥ 1/5 Lean
checks the explicit contraction 1993/2000 given the endpoint bounds.
This is deterministic infinite-population selection. It needs standing
variation, and makes no finite-population guarantee.

## Which winners keep a common record?

Every homogeneous local table admits a finite prefix followed by a
repeatable word returning inventory and memory to the same state while
adding one record at only the middle site. For example with BN take
edges 01,12 then repeat 01,12,01. Arbitrarily large skew is possible
even on finite prefixes of positive probability. This is a worst-case
claim, with no assertion about typical skew.

For homogeneous HH let each edge count its successful bilateral
exchanges. Each site's completed count is the minimum of its two
incident edge counts. Their difference is its signed inventory, of
magnitude at most one. Since every two edges meet, the record counts
stay within one for every contact sequence. They grow under fair
contacts by the paired policy in the earlier triangle. This is a property
of homogeneous groups, with no bound on cumulative skew during invasion.

## Verification and scope

The script solves all 969 unordered triples. Relabelling the triangle
preserves the rules, including same versus opposite. The 81,879 reachable
profile-states yield 2,601 focal payoffs. For each triple, exact elimination
of the balance equations with one row replaced by normalisation has
nonzero pivots. This gives a unique stationary law on reachable states.
The script checks nonnegativity, normalisation and every balance. Cesàro
occupation averages converge because every subsequential limit is
stationary. Lean checks five scalar steps including odds contraction,
convergence and the record inequality. The enumeration is separate.

The clock is a count shared to bounded error. The interaction opportunity
order, hardware, payoff conversion and copying generations are supplied.
The model selects among these mechanisms. It does not derive a reversible
oscillator substrate, chronology itself or the hardware's physical price.
