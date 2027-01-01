# Who pays for the second slot?

A receiver can benefit from a new memory rule only once someone funds a shared gate. Yet the receiver can need that new rule to recover the cost of funding it. This creates a range of prices where either change alone fails and both together pay.

## A voluntary upgrade

Two readers meet at random in a large population. Each independently commits to a memory policy and whether to pay c for a second slot. Commitments precede observation of the partner. Either payment widens a shared narrow gate for the encounter. Two payments buy no extra benefit and each payer incurs its own cost. No transfers or agreements are available.

Use the [gate comparison](ECHO_GATES.md) with one gate, individual passage fixed at 5/16 and a uniform score over the first two decisions. The opening probability adjusts to capacity. Both readers see the same resource movement and each incurs its own error. All other costs are equal. Losses and c below are in units of 2⁻⁴⁴ expected mistakes per scored decision.

The [checker](../checks/verify_echo_sponsor.py) enumerates 16 deterministic writes, 16 route pairs and 16 trace correction tables for each gate. Each policy applies unchanged at both decisions and cannot condition on the funding outcome. The same two policies rank first and second in opposite orders. Both use the route and response from the [invasion model](ECHO_RESET_INVASION.md). All remaining policies lose to both under either capacity, hence also under every mixture.

| Saving against the narrow copier before paying | Narrow | Wide |
|---|---:|---:|
| Copy the flag | 0 | B = 778567680 |
| Reset on the flag | −A = −225605619 | G = 1022633676 |

## Two barriers

Start among nonpaying copiers. For B ≤ c < G, changing memory alone loses A and paying alone gains at most zero. A paying reset reader gains G − c. An improving mutation path restricted to one choice at a time can therefore miss the best response. This statement allows neutral or losing intermediates to occur by drift.

For G ≤ c < 2G, no individual gains strictly by offering alone. Yet one paying reset reader paired with a nonpaying reset reader saves 2G − c in total. Splitting the fee would make both better off. The game supplies no means of enforcing such a split.

## A minority can sustain a shared gate

If a fraction x offers, a nonpayer gets a wide gate with probability x. The best nonpayer saves the larger of Bx and (A+G)x − A. An offer guarantees a wide gate, so a payer always prefers resetting and saves G − c.

For 0 < c < G these payoffs meet at a unique interior share. Below it offering pays more than either passive choice. Above it the best passive choice pays more. At any positive price a population of universal payers invites nonpaying reset readers.

* When x is below A/(A+G−B), about 48.03%, nonpayers copy. The equilibrium share is (G−c)/B.
* Above that threshold nonpayers reset. The share is 1−c/(A+G).
* At the boundary both passive choices tie. The price is 250743017926348/386561 in the scaled units.

This is a symmetric game equilibrium. The payoff comparisons do not establish convergence under mutation or finite population sampling. Duplicate payment, random matching, the inherited bit and the availability of an upgrade are assumptions. The absolute gains are small. G corresponds to about 0.00005813 mistakes per decision.

[Lean](../lean/mathlib/Unification/Signalling/EchoSponsor.lean) verifies the cost intervals, payoff ordering and equilibrium branches given the scaled errors. Python checks the errors and the competing policies directly from the exchange kernel.

Run `python3 -B checks/verify_echo_sponsor.py` from the root and `lake build Unification.Signalling.EchoSponsor` in `lean/mathlib`.

The [inheritance model](ECHO_LINKAGE.md) tests how two separately introduced changes can combine.

The [movement cue](ECHO_TARIFF.md) lets readers switch tables after a resource moves.

**Thesis.** Shared resource infrastructure and the rule for interpreting its consequences can depend on each other. The benefits of a working arrangement alone cannot explain how it arose.
