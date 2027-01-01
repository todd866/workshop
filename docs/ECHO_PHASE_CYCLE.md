# Can a temporary change write and erase a population memory?

Yes in the deterministic [phase choice game](ECHO_PHASE_CHOICE.md) with [ongoing editing](ECHO_PHASE_BRANCHES.md). Start, for example, with everyone using single-contact reader 9. Change only the probability e that a requested setting is reversed. Keep τ = 10⁻⁹, the same price, the same 96 designs and the same rule for reproduction throughout.

| Operation | Setting error | Result on return to the common setting |
|---|---:|---|
| Write | 4.6% | More than 98.9% use the disagreement rule |
| Erase | 4.9% | Fewer than 0.22% use it |
| Write again | 4.6% | More than 98.9% use it again |

The common setting is e* = 259774681/5474165760, about 4.74547%. The two outcomes stay separated for **arbitrarily long holds**, even if e varies within e* ± 10⁻⁷. Either operation works after either previous outcome. Each forcing stage of 6,000,000,006 generations suffices. This is a conservative upper bound, far from a biological timescale. The population can ramp between the two extremes at any speed provided it stays in the stated interval and spends the required time at each extreme.

This is hysteresis in the use of a response. It goes beyond finding [two local attractors](ECHO_PHASE_STABILITY.md) or [turning points](ECHO_PHASE_TURNS.md). It does not identify exact switching points, imply convergence to a unique periodic orbit or give indefinite memory in finite populations.

## Comparing groups of designs

Use frequencies R for 9 and 10 together, A for 21, Y for 85, and Z for the remaining 92 designs. The response of interest occurs in 21, 53 and 85. Write K = R+Y, p for all sign-one payers and q for all sign-zero payers. In particular q ≤ Z. In millions of score units let B be the fitness of 9 and 10. The [phase payoffs](ECHO_PHASE_CHOICE.md) give

    E = 194.83101075 − 4105.62432 e,     D = 4105.62432 (0.5−e)
    P = fitness of 85 = B + E − Dq
    fitness of 21 = P + 900 − D(1−p)
    fitness of 53 = B + E − D(2−p).

Throughout the sweep −7 < E < 6 and 1851 < D < 1865. Within the common interval |E| < 0.0005. In ratios omit the common normalisation. Each design retains its frequency times fitness and receives τ times each neighbour's frequency times fitness. Each incoming edge therefore brings between 0.0525 and 0.053 times the source frequency. Only 21 and 85 are adjacent within the four core types. All Z types have fitness at most B−810.

## A region that survives both operations

Maintain Z/K ≤ 0.001 and A/K ≤ 1.1. Both hold at the stated start. Before normalisation K grows by a factor at least B−9, whereas Z receives at most 7 × 0.053 × 2.101 K in edits besides its faithful copies. This preserves the Z bound. If A/K ≥ 1.099 then p ≤ 1.001/2.099 < 0.48, so A has fitness below B−50 and receives at most 0.053 × 1.001 K. Its ratio falls. Further below the boundary it cannot jump across in one step.

For this and the A/Y tests below, the absolute change in the ratio is less than 0.001. The numerator ratio is at most 1.13, all fitnesses lie between 0.9996 B and 1.0001 B, and total incoming edits in denominator units are at most 7 × 0.053 × 2.2. The latter uses the tighter R/Y bound when dividing by Y.

## Steering to either side

After six steps every design has frequency at least (1/(2 × 10⁹))⁶. A path can edit the five bits and funding choice and copy on unused steps. Each prescribed step carries at least that one-step fraction of its parent mass. Thus either R/Y or Y/R is below 2¹⁸⁶.

At 4.6% we have P ≥ B+4. For r = R/Y,

    r′ ≤ [B r + 2 × 0.053 × 0.001 (1+r)] / (B+4).

At 4.9% we have P ≤ B−6. For r = Y/R,

    r′ ≤ [(B−6) r + 0.053 × 1.101 (1+r)] / B.

Each affine upper map has fixed point below 0.01 and slope below 1−3/53,000,000. Every 20 million steps halve the positive excess over its fixed point. After 200 blocks r ≤ 0.02 and stays there under that forcing. In either case Z divided by the larger group is at most 0.0011.

## High use

With R/Y ≤ 0.02 put h = A/Y. When h ≥ 0.979 we have p < 0.507 and the fitness of 21 is below P−10. When h ≤ 0.901 we have p > 0.520 and that fitness exceeds P+4. Incoming edits to A include at least 0.0525 Y from Y. Incoming edits to Y are at most 0.053(A+Z). Thus below the lower band h increases by at least 0.0525/53,000,000 per step. Above the upper band the decrease is greater than this. With the one-step bound, one billion further steps suffice to reach and keep 0.9 ≤ h ≤ 0.98.

Write c for the share of type 53 divided by Y and d for all other sign-zero payers divided by Y. Now p < 0.53. The two groups have fitness at most B−2710 and B−900. Only A and Y among the core feed 53. Only R feeds the other sign-zero payers. Incoming edits in Y units are therefore at most 0.053 × 1.9811 and 0.053 × (0.02+7 × 0.0011), respectively. With denominator growth at least B, a further 50 blocks give

    c ≤ 0.0000395,     d ≤ 0.0000017.

These limits sustain themselves all the way back to e* + 10⁻⁷. Indeed q ≤ (c+d)/1.9. Including the inflow from A, the growth factor of Y is at least

    B + 0.0525 × 0.9 − 0.0005 − 1865(c+d)/1.9 > B + 0.0063.

This also protects R/Y ≤ 0.02 since 0.02 × 0.0063 exceeds 2 × 0.053 × 0.0011. All the high bounds therefore hold together by induction. The fraction using the rule is at least 1.9/1.9211 > 0.989.

## Low use

With Y/R ≤ 0.02, p ≤ 0.0211 and the fitness of 21 is below B−890. Its inflow in R units is at most 0.053 × 0.0211. In 50 blocks A/R falls below 0.00001. Meanwhile types 41 and 42 have fitness B−900 and receive at least 0.0525 R from R. Their combined ratio to R reaches 0.00005 from below within the same time, since R grows by at most B+2 × 0.053 × 0.0011. Both tighter bounds persist. Another 50 blocks bring Y/R below 0.001 using P ≤ B−6 and inflow at most 0.053 × 0.00111 in R units.

These bounds hold on return down to e* − 10⁻⁷. Indeed q ≥ 0.00005/1.00211, which keeps P below B−0.0918. This deficit times 0.001 exceeds 0.053 × 0.00111. The total using the rule is at most 0.001+0.00001+0.0011 < 0.0022.

## Checks and interpretation

Run `python3 -B checks/verify_echo_phase_cycle.py` from the root and `lake build Unification.Signalling.EchoPhaseCycle` from `lean/mathlib`. Lean checks the control range, selected boundary inequalities, deadline arithmetic and a scalar barrier lemma. Python checks exact rational bounds, the edit graph and the remaining margins. The induction and group comparisons are written arguments. No trajectory was simulated for billions of generations.

The [finite sampling bound](ECHO_PHASE_HOLD.md) tests retention after preparation.

**Thesis.** The population can remember a past change in the reliability of a shared signal through who carries the response. No individual stores the earlier error rate. The memory here is a population composition sustained by selection and copying. The setting mechanism and its physical costs still require a separate account.
