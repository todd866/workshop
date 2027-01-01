# Can a dimmer reporter mimic a change in cellular memory?

A drop in the fraction of cells responding less strongly the second time can arise from a detection floor. A rise in the fraction with two similar positive responses is harder to explain that way. The distinction matters when evaluating whether a paired response can be reduced to a fresh draw each cycle, as in the [timing alternative](ECHO_RECOVERY.md).

## The published comparison

[Ben Meriem et al., Cells (2019)](https://pmc.ncbi.nlm.nih.gov/articles/PMC6627694/) followed a yeast transcriptional reporter across two short osmotic stresses four hours apart. Section 2.4 uses peak amplitudes relative to separate baselines and describes a 5% ratio tolerance. Figure 2 classifies 708 cells across three experiments. Standard errors are reported. Profiles 1, 2 and 3 correspond to a lower, higher or similar second response among positive pairs. Profiles 4 and 5 are second-only and first-only responses.

The authors report 55 ± 11% lower and 18 ± 7% higher. After relocation the lower fraction was 28 ± 4%. Figure 4B also shows weaker expression in a separate longer stress assay. [Figure 4C](https://pmc.ncbi.nlm.nih.gov/articles/PMC6627694/#cells-08-00582-f004) shows a conspicuous increase in profile 3. The following sensitivity analysis uses loose visual cutoffs of at most 5% before and at least 15% after for the central bars. These are scenario inputs, not confidence limits or raw counts.

## Would swapping the two measurements matter?

Write x and y for the first and second positive amplitudes. One implementation takes a decline when 20x > 21y and a rise when 20x < 19y. This treats the stated tolerance as additive around x/y = 1. The exact scoring code is unspecified. A pair (41,39) counts as a decline but its reverse counts as similar. So the decline-minus-rise gap need not measure the whole asymmetry.

Let D be the decline fraction, U the rise fraction, T positive ties and Z all pairs with a zero. Reversing every pair gives a decline fraction between U and U+T. The decline event and its reversal are disjoint. Total variation between the paired law and its reversal is therefore at least

    max(0, D − U − T) = max(0, 2D + Z − 1).

Taking the reported central D as a distribution gives at least 0.10 even ignoring Z. Using the central U and T ≤ 0.05 gives at least 0.32. These are descriptive plug-in bounds. Three experiments and the reported uncertainties preclude reading them as population lower confidence limits. Even genuine time asymmetry can come from changes in baseline, exposure history, cell composition or measurement. A fixed mixture of cell types whose paired responses are each exchangeable remains exchangeable.

## A check on the attenuation explanation

Multiply both positive amplitudes by a common positive gain. Set a value to zero if it falls below a fixed floor. Lower gain can cause a decline pair to lose its smaller second signal. In the [synthetic check](../checks/verify_echo_exchange.py) this alone moves the decline fraction from 55% to 28%. Those constructed pairs illustrate the ambiguity and do not estimate the unreported amplitudes.

However, if both signals survive, their ratio is unchanged. A cell scoring as a positive tie at lower gain must have scored as a positive tie at higher gain. This applies to any fixed ratio tolerance and allows cell-specific attenuation shared between pulses. Under the same latent cohort and a fixed denominator, positive ties cannot increase. This model cannot reproduce the full central profile shift.

If double zeros are excluded, compare the retained denominators. With at most 5% ties initially and at least 15% afterwards, the later denominator could be at most a third of the original under pure attenuation. This is a prediction about selection under a common latent distribution. The experiment compares different strains. Independent sampling, additive noise, altered expression dynamics, and uncertainty about which trajectories entered the denominator all matter. No observed exclusion rate follows from this calculation.

## What to carry forward

Preserve all five classes, double zeros, baseline estimates and replicate membership. A reciprocal scoring rule such as x > 1.05y or y > 1.05x gives exact reversal symmetry. Compare raw and thresholded changes by replicate. The paper also reports peaks of 77.14 and 55.44 in section 3.1, a 28.1% decline by ratio of those numbers, alongside a stated 20% average decrease. A mean of individual changes and a change of population means can differ. Figure 1D concerns 97 cells. The two summaries need their estimators identified before reuse.

[Lean](../lean/mathlib/Unification/Signalling/EchoExchange.lean) verifies the integer scoring implications, gain invariance, floor tests and denominator arithmetic. The variation argument is on paper. Run `lake build Unification.Signalling.EchoExchange` in lean/mathlib. Run `python3 -B checks/verify_echo_exchange.py` from the repository root for 10,201 integer pairs, three gains and synthetic counterexamples. No raw cell data were analysed.
