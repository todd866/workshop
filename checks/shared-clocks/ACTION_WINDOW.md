# Can a small stationary reference serve a million imperfect readers?

[Lean](ActionWindow.lean) · [Checks](check_action_window.py) · [Exact local access](ACTION_JOINT.md)

Yes, if the target is individual accuracy in a conditional binary readout. In this example each of a million readers is correct with probability above 99%, but the chance all are correct together is below 1.5%. The reference occupies just 15 consecutive energy levels. Exact local access would require a span of at least a million energy steps under the [earlier assumptions](ACTION_JOINT.md).

## What is measured

Let $g$ binary sites have equal excitation spacing. Write $|D_k\rangle$ for the normalised equal superposition of strings of weight $k$. Choose $m$ consecutive layers starting at $a$ with $2a+m=g+1$. Here $m$ counts occupied levels, **not** ticks. Form the stationary state

$$\sum_{i=0}^{m-1}x_i |D_{a+i}\rangle |m-1-i\rangle,\qquad
x_i\propto\sin((i+1)\pi/(m+1)),\qquad\sum_i x_i^2=1.$$

The total charge is always $a+m-1$. The reader energy still grows with population. Only the reference bandwidth stays small.

Measure the reference in a Fourier basis of even size at least $m$. Condition on phase zero or $\pi$. The latter adds a sign $(-1)^k$ up to a common phase. Each reader measures in the plus/minus basis, guessing zero from plus and $\pi$ from minus. For the 15-level example use 16 Fourier outcomes with one unoccupied energy level. All outcomes are equally likely. The two selected ones occur with combined probability **1/8**. No transmission of the answer to the readers is assumed. This is neither an unconditional success rate nor a sequence of repeated independent trials.

## Two different reliability targets

| Readers | Individual correct | All correct in one joint read |
|---:|---:|---:|
| 100 | 99.45% | 82.18% |
| 10,000 | 99.04% | 10.26% |
| 1,000,000 | 99.04% | 1.03% |

These values use the sine profile and 15 levels. Joint success means every site gives the correct answer, not the success of a collective decoder or a majority vote. The outcomes are correlated.

Counting one-bit flips between adjacent layers gives the single-site bias $2P_{\rm local}-1$ as

$$\frac{2}{g}\sum_{i=0}^{m-2}\sqrt{(g-a-i)(a+i+1)}\,x_i x_{i+1}.$$

Within the symmetric layer model, nonnegative amplitudes maximise the bias for fixed magnitudes. The square root lies between $a$ and $(g+1)/2$. The unweighted neighbour sum is at most $\cos(\pi/(m+1))$ for unit squared norm. Lean proves the latter by a sum of squares and checks equality for the sine profile. Consequently the best local accuracy tends to

$$\frac{1+\cos(\pi/(m+1))}{2}$$

as $g$ grows through compatible sizes at fixed $m$. For $m=15$ that is about 99.039%.

All correct is the squared projection on the uniform plus string after correcting the sign. Thus

$$P_{\rm all}=2^{-g}\left|\sum_i x_i\sqrt{\binom g{a+i}}\right|^2
\le m\,2^{-g}\binom g{\lfloor g/2\rfloor}
\le \frac{m}{\sqrt{g+1}}$$

for even $g$ in the last inequality. The first inequality uses Cauchy–Schwarz. Maintaining a fixed positive all-correct probability requires at least order $\sqrt g$ levels for this readout. No error independence is used.

## Scope and reproduction

Lean checks the scalar neighbouring-layer inequalities, the even central binomial estimate, the joint bound for normalised real amplitudes and the numerical threshold comparisons. The stationary construction, conditional amplitudes, counting of bit flips and limit argument are written derivations. Python checks both phase outcomes against explicit amplitudes through 12 sites, then evaluates the layer sums in floating point. The million-site result requires no million-qubit simulation.

From Workshop with Mathlib built

~~~bash
python3 -B checks/shared-clocks/check_action_window.py
d=$(mktemp -d)
cp checks/shared-clocks/ActionWindow.lean "$d/"
cd lean/mathlib
lake env lean -j1 -DwarningAsError=true "$d/ActionWindow.lean"
~~~
