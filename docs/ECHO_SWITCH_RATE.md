# Could measurement timing alone explain the yeast division-rate contrast?

For the recorded timestamps and an ideal half-duty square wave, a static response fitted by cumulative regression cannot reproduce the full contrast. This holds separately in three experiments. The comparison concerns switching periods within a single medium pair. It complements the [reporter comparison](ECHO_PHASE_DATA.md), which varied which inputs coincided.

## Reconstructing the rates

[Duveau et al., eLife (2024)](https://doi.org/10.7554/eLife.88750) describe opposite frequency effects for glucose and osmotic fluctuations. Their Figure 3 source tables give the field summaries. The column Growth.Relative.New.Death reproduces all eight supplied group means to within 10⁻⁹ per minute. The methods describe counting living nuclei where death data are supplied.

For the 26 single-input fields with 24 and 96 minute periods represented in the same experiment, join the Figure 2 supplement 2 time series by experiment, strain, field position and period. Retain numeric cumulative observations between the first and last listed frames inclusive. Regress Cumulative.Relative.New on Time.Relative with an intercept, converting seconds to minutes. All 26 slopes match the Figure 3 field values within 10⁻⁹ per minute.

| Experiment | Figure 3 input | Fields per period | 24 min | 96 min | Minimum relative error needed | Largest timing error |
|---|---|---:|---:|---:|---:|---:|
| 12 | Glucose | 5 | 4.689 | 2.648 | 25.39% | 0.77% |
| 11 | Osmotic | 3 | 4.210 | 5.254 | 5.19% | 0.69% |
| 47 | Osmotic | 5 | 4.020 | 6.108 | 2.60% | 1.04% |

Rates are field means in 10⁻³ per minute. The final columns compare the nearest endpoints of the two field ranges with an upper bound over starting phases. They are not statistical error bars.

**Metadata caveat.** Experiment 12 in the supplement d–f file carries Glu2Sor1 in Environment.2. Figure 3 gives Glu0, consistent with the supplement caption describing glucose fluctuations. The field identifiers and slopes match. We use the Figure 3 assignment and cannot adjudicate the medium from the numerical traces alone. Experiments 11 and 47 do not depend on that choice.

## Test a static response at the actual timestamps

Suppose the division rate is a or b according only to the present medium, with common nonnegative levels across fields of the same experiment. Both media occupy equal time in each full period. Allow each field an arbitrary starting phase. With A(t) the integrated time spent in the first medium, the ideal cumulative response is a constant plus bt + (a−b)A(t). A slope with intercept is therefore b + (a−b)w where w is the slope of A against time. The relative departure from (a+b)/2 is bounded by |2w−1| whenever a+b is positive.

For period P and offset s use the primitive

    A(t) = floor((t+s)/P) P/2 + min((t+s) mod P, P/2).

Its additive constant drops out. As s varies, the fitted slope is continuous and piecewise affine. The absolute deviation achieves a maximum at an offset where some sample coincides with a switch. The exact rational check evaluates every such offset, using the supplied timestamps rather than assuming uniform spacing.

Let H be the smallest observed rate in the faster group and L the largest in the slower group. If every estimate is within relative error e of the same positive baseline then (1−e)H ≤ (1+e)L. Thus e ≥ (H−L)/(H+L). Even this conservative requirement exceeds the timing bound in each experiment.

## What remains unidentified

The result excludes a specific deterministic explanation. It does not bound counting noise, finite switching times, tracking errors, chamber effects or variation in the underlying rates. Periods were assigned to different positions within each experiment. A response to a transition or a delay could produce frequency sensitivity without a learned code.

For the combined inputs, simultaneous stress had a higher division rate than alternating stress in every field comparison within experiments 31, 46 and 51. The mean ratios were 1.40, 2.42 and 1.63. These experiments do not cross both periods within the same identifier. The separate reporter study used different experiment identifiers. Its larger alternating-stress signal cannot be paired cell by cell with slower division here.

## Reproduction

[Lean](../lean/mathlib/Unification/Signalling/EchoSwitchRate.lean) checks affine interpolation, the mixture identity and the relative-error inequality. Run `lake build Unification.Signalling.EchoSwitchRate` in lean/mathlib. The [analysis](../checks/verify_echo_switch_rate.py) verifies both archive hashes and uses exact arithmetic for the regressions and extrema. The printed table uses rounded numbers.

```sh
curl -fsSL 'https://pmc-oa-opendata.s3.amazonaws.com/PMC10990491.1/elife-88750-fig3-data1.zip' -o fig3.zip
curl -fsSL 'https://pmc-oa-opendata.s3.amazonaws.com/PMC10990491.1/elife-88750-fig2-figsupp2-data1.zip' -o fig2s2.zip
python3 -B checks/verify_echo_switch_rate.py fig3.zip fig2s2.zip
```
