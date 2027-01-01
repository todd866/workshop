# Can every smaller group miss a distinction that changes a collective decision?

Six readers can have identical joint histories in every group of five and still need different decisions about requesting additional information. One bit of the pooled count per window can identify the difference over time. This is a constructed example with a supplied dependence law.

## Two ways of sharing sources

Keep the [pulse and carry protocol](ECHO_RESIDUAL.md). Divide 2m readers into m fixed pairs. Each window has a fixed hidden target. Each pair either receives two independent streams or duplicates one stream. Across pairs the stream draws are independent given the target and the sharing choices.

In regime E choose uniformly among sharing patterns with an even number of duplicated pairs. Regime O uses odd patterns. Redraw the pattern independently each window. Every stream has the same marginal law conditional on the target. Even a complete history of one member gives no information about its pair's sharing choice.

This uses the [proper-subset parity argument](../lean/mathlib/Unification/StatAudit/Parity.lean) on the source choices. For a specified observation in pair i let xᵢ and yᵢ be its conditional probabilities under independent and duplicated streams. The difference between the two regime probabilities of the joint observation is

    2^(1−m) ∏ᵢ (xᵢ−yᵢ).

Expanding the product assigns a plus sign to even sharing patterns and a minus sign to odd ones. Missing either member of any pair makes that factor zero. Hence every proper subset has the same law, including conditional on the target. This also forces equality of the first 2m−1 moments of the pooled pulse count P, since each monomial uses at most that many readers. Separate marginal summaries do not preserve the simultaneous joint observation.

## A single bit that survives pooling

Let θ be the conditional mean of (−1) raised to one reader's pulse count. For the sign of a pair's total, the independent mean is θ² and the shared mean is 1. The same factorisation gives

    E[(−1)^P | E] − E[(−1)^P | O] = 2^(1−m)(θ²−1)^m

at fixed target. The absolute difference in odd-count probabilities is at most 2^(−m). This bit can become very weak as the number of pairs grows.

With three pairs, 28 observations per reader and equally likely targets A and B, the odd-count probabilities are 0.500 and 0.375 to within 10⁻¹². For a fixed regime, independent windows and equal regime priors, the best classifier using these bits first reaches 90% accuracy at 104 windows (90.203% rounded). It counts odd windows and chooses the more likely regime. No target labels are needed. Any observer restricted to one proper subset per independent window chosen before that window has only chance accuracy under these priors.

## What changes for the receiver?

As in the [query audit](ECHO_AUDIT.md), a correct decision earns one unit and the final exchange costs 0.01. For six readers and 28 readings each the evidence threshold is 193. At P = 94 the best count-only decision is B in both regimes. Asking allows a switch to A if at least five carry bits remain set. This is also the best decision given the count and carry total in the example.

| Regime | Probability of P = 94 | Conditional accuracy gain | Gain after price |
|---|---:|---:|---:|
| E | 3.5161% | 0.010181 | +0.000181 |
| O | 4.3851% | 0.009770 | −0.000230 |

The effect is small and selected by search. Keeping the previous price fixed, we scanned lengths 1 through 30 and every ambiguous pulse count. Only length 28 at count 94 gave strict opposite choices. At the earlier length of 44 the regimes agree on whether to ask at all three ambiguous counts. The calculation does not charge for acquiring or maintaining the regime estimate.

**Thesis.** A receiver could retain a low-dimensional distinction about how sources share information even when every lower-order measurement misses it. This construction supplies the parity constraint and the phase reader. It does not establish how either would emerge in a cell.

## Verification

[Lean](../lean/mathlib/Unification/Signalling/EchoHiddenGroups.lean) proves the product identity for arbitrary lists of pairs of weights, cancellation with a missing distinction and the repeated sign formula before normalisation. The interpretation as history probabilities and the moment argument are on paper. Run `lake build Unification.Signalling.EchoHiddenGroups` from `lean/mathlib`.

The [exact calculation](../checks/verify_echo_hidden_groups.py) mixes source partitions using their binomial multiplicities. It checks conditional moments through order five, the sign formula, the scan and the numerical control. For classification it uses rational binomial probabilities at 1/2 and 3/8. Coupling each window to the rounded law bounds the accuracy error by the number of windows times 10⁻¹². The check verifies that this cannot change the first crossing. Run `python3 -B checks/verify_echo_hidden_groups.py` from the repository root.
