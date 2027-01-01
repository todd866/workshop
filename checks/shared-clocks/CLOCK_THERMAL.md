# Preparing collective phase order by reversible local collisions

[Equilibrium gap calculation](CLOCK_NOTCH.md) · [Exact checks](clock_thermal.py) · Output

The phase law in the gap calculation can actually be reached in distribution on any finite tree from uniform independent offsets. Each microscopic interaction below has an exact inverse. The price is a supply of fresh thermal degrees of freedom. There is also a lower bound on how many rounds of local communication the preparation needs.

## Collision rule

Use the tree of internal vertices in the gap calculation. At each vertex write σ = H + depth modulo P, with H = X + Y − Z + 1 from its three children. Energy is J times the number of disagreeing edges of σ. Hold X and Y fixed in each group and change Z to implement a phase change. No offset belongs to two groups.

Pick a uniform vertex. Supply a fresh uniform proposal r modulo P and a reservoir level q in {0,1,2,3,4} with probability proportional to W^(4−q), where W = exp(βJ). Let Δ be the change in incident disagreements under σ ↦ σ + r. If q − Δ is in range, apply

    (σ, r, q) ↦ (σ + r, −r, q − Δ).

Otherwise do nothing. The reverse proposal has cost −Δ and restores the original reservoir. The joint map is an involution preserving system plus reservoir energy. Summing the paired equal Gibbs weights over reservoir and proposal gives detailed balance for the visible phase update. Degree at most four ensures some reservoir level accepts every proposal. Thus single-site moves connect all phase configurations and zero proposals give self-loops. The finite chain converges to the specified Gibbs law.

The full offset process has conserved masks X and Y. Starting from uniform independent offsets, they stay independent of σ. A common shift leaves the phase law invariant at every step, so each complete triple is uniform. Any incomplete triple gives uniform entries independent of the phases. Hence any five offsets remain jointly uniform at a single step. This says nothing about histories of those offsets.

With b = P−1 the mean heat delivered to outgoing reservoirs per edge from start to equilibrium is J[b/P − b/(W+b)], by energy conservation and the tree transition law. This excludes preparing proposals, selecting sites and reusing reservoirs. Keeping outgoing variables permits reversal. Ignoring them gives the reduced dissipative dynamics.

## Locality still costs depth

Suppose parallel layers propagate dependence at most one edge per layer from independent initial variables and independent local random inputs. Require common-shift symmetry, also conditional on any independently selected schedule. Two vertices distance D apart at depth n with 2n < D then have disjoint input sets and uniform phases, so their chance of equality is 1/P. The target Gibbs probability is

    1/P + (1−1/P) ((W−1)/(W+b))^D ≥ 1 − D b/(W+b).

The equality follows by iterating the edge channel on centred functions. The bound follows by counting any mismatch along the path. Their difference from 1/P lower bounds total variation distance to the full target. For P = 961, W = 64b³ and D = 923,521 the distance exceeds 0.983 until at least 461,761 layers on a tree containing such a path. This concerns the full phase law on that larger tree. It gives no mixing time estimate for the earlier 93,481-layer gap event. Any finite-preparation error in total variation subtracts from that event's probability guarantee.

## What this contributes to the clock hypothesis

The equilibrium calculation can now be separated into preparation and readout. The local dynamics can prepare a common relative phase with no preferred absolute phase. A schedule, interaction graph, preferred lag and reservoir distribution were supplied. Periodic motion still has to be supplied to read the gap as a clock. In particular, if site updates occur at independent Poisson times in equilibrium, the resulting phase chain satisfies detailed balance. A fixed binary label of it must pass the PRE equilibrium constraints. A violation would require some additional ingredient in the dynamics or observation rule.

The script checks every reservoir and proposal for every neighbourhood of degree one through four at P = 3 and 5, plus six selected degree-four neighbourhoods at P = 9. It checks conservation, reversal, positive transitions and detailed balance. The general argument above is analytic.
