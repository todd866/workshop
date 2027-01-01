# Can partner assignments alone decide whether a response survives?

Yes. Start at the mixed equilibrium of the [replacement model](TRANSFER_REPLACEMENT.md). Rearrange a small fraction of the nonpayers among themselves, preserving the counts of every type and schedule. One direction leads to an all-contributor population. Reversing the rearrangement leads to an all-nonpayer population. Every initial pairing converges to one of three stationary populations, including the unstable mixed one.

This paper argument covers early newborns, activation price 1/9 and replacement probability δ equal to 0.001 or 0.01 per block. The mixed contributor fractions are respectively about 1.85% and 86.5%. Neither census fraction alone specifies a basin boundary. We use deterministic population proportions, fresh independent paths, proportional births, random matching of loose readers and no mutation.

## A change hidden from every individual count

Represent pairs by a symmetric probability matrix P on the six type and schedule labels. Each pair appears in both orientations with equal weight. In the nonpayer by nonpayer block, in early, middle, late order, add a small signed multiple ε of

    [ 4   3  −7 ]
    [ 3  −8   5 ]
    [−7   5   2 ].

Each row sums to zero. Both signs are feasible at the mixed stationary population because random rematching gives positive mass to every nonpayer pairing. Every schedule can enter the loose pool with positive probability, as the path rows show.

Nonpayers never maintain contact with each other. The change in their next early mass in units of ε/64 is 3×13 − 7×17 + 5×16 = 0. The middle change is 3×(−9) − 7×(−11) + 5×(−10) = 0. Late mass follows by conservation. Independent survival scales these zero changes equally. The next retained pairs, loose survivors and contributor earnings are unchanged. But aggregate nonpayer earnings change by −3ε/8, so positive ε increases the contributor share of births. The argument below shows why even this tiny difference persists.

## How fast do pairings forget?

Write x for the contributor fraction and N for a neutral update that replaces each death with a newborn of the same type. Let F be the actual update. Use the sum of absolute entries throughout. For loose endpoint mass l of total L, rematching adds l ⊗ l / L. Its derivative in direction v is

    v ⊗ z + z ⊗ v − (sum v) z ⊗ z,     z = l/L.

Its norm is at most 2‖v‖ + |sum v|. Thus N is globally 3-Lipschitz since the retained and loose parts split each input row's mass.

At fixed x, differences have zero sum within each focal type. Decompose each into differences of rows with the same focal type, with total positive weight half the norm. With both partners alive, write lᵢ for a row's loose schedule vector and hᵢ for its retention probability. Exact enumeration gives

    max hᵢ = 255/4096,
    max (‖lᵢ−lⱼ‖ + |hᵢ−hⱼ|/2) = 9/16

where the second maximum compares rows of the same focal type. The first bounds the held contribution and the second bounds rematching by the derivative estimate. With only the focal member alive the loose row diameter is at most 9/16. Focal death contributes a constant newborn row within type. Taking the survival mixture gives contraction at most 2559/4096 < 5/8.

Hence a unique neutral stationary pair law S(x) exists for every x. Relabelling enough endpoints to change x by m alters the ordered pair law by at most 4m, by a union bound over the two ends. Insert this relabelled law between two stationary laws. Global Lipschitz continuity and then fixed-census contraction bound their distance G by 12m + (5/8)(4m+G), giving G ≤ 40m.

## A quantity that increases on every nonstationary step

Let e = ‖P−S(x)‖, m = |x′−x| and D = |x−x★|, where x★ is the unique interior tie. The only difference between F and N is the type distribution of births. Loose mass is unchanged and its vector changes by 2m in norm. Rematching therefore changes by at most 4m. Consequently

    e′ ≤ (5/8)e + 44m.

The [stationary derivative check](TRANSFER_REPLACEMENT.md) puts the neutral return advantage strictly below zero left of the tie and above zero right of it. At S(x) proportional births therefore move away from the tie or stay fixed. The birth share at P differs from that at S(x) by at most e/10. Indeed row rewards lie in [27/16,63/32]. For each type, centre rewards at the interval midpoint since its total mass is fixed. The sum of absolute changes in the two reward totals is at most half the range times e. Dividing by the minimum total bounds the change in their normalised share by e/12. Thus either D′ ≥ D+m or m ≤ δe/10 ≤ e/1000 and D′ ≥ D−m.

It follows in either case that V = 250D−e satisfies

    V′−V ≥ (2/25)e + m.

Since V ≤ 250, both errors and absolute census movements are summable. The census converges, e tends to zero and continuity gives a stationary limit. Only zero, the interior tie and one qualify. Positive V prevents reaching or crossing the tie, since a step towards it has m ≤ e/1000 < D. Positive V also excludes convergence to the tie, where V would vanish.

For the rearrangement above, N sends the perturbed pair law exactly back to the mixed equilibrium in one block. The actual update instead moves the census by m > 0 with e′ ≤ 44m. Hence V′ ≥ 206m > 0. The sign of the first change therefore selects the final population. This gives a sufficient basin test without classifying every initial matrix by a closed formula.

The [finite population argument](TRANSFER_FIXATION.md) adds random deaths, parent draws and matching.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferInstability.lean) checks the shift, progress, crossing and first-step inequalities, the finite telescoping bound and swap arithmetic on common integer scales. The [checker](../checks/verify_transfer_instability.py) enumerates all 36 ordered rows, checks the contraction constants and swap, and tests four one-step perturbations of a uniform population. The stationary derivative signs come from the earlier replacement checker. The norm, convergence and biological interpretation arguments are on paper. Run `python3 -B checks/verify_transfer_instability.py` and `python3 -B checks/verify_transfer_replacement.py` from the root and `lake env lean Unification/Signalling/TransferInstability.lean` in lean/mathlib with imports built.

**Thesis.** A population can carry consequential information in who meets whom. Here one round of contact transfers that information into reproductive weights even though the pairing change leaves no trace in the next neutral schedule counts. Infinitesimal differences in a deterministic model need not survive demographic noise.
