# Which sampling offsets expose a hidden timing record?

[Lean](ActionOffset.lean) · [Checks](check_action_offset.py) · [Timing marker](ACTION_MARK.md) · [Gravitating clock](ACTION_APERTURE.md)

For phase spread below two turns, a real Lipschitz pointer hidden at every positive integer tick must leave a signal in the half ticks. A quarter-tick shift can miss it forever. A weighted sum of the offset readings recovers the original contrast without measuring at time zero.

## Scope

Keep the assumptions of ActionMark. At time $t$ in units of the original tick, let $D(t)$ be the unmarked return probability minus the marked one, using a fresh preparation per test. For independent draws of branch phase $x,y$ let $z=x-y$, $|z|\le A<4\pi$. A real unit pointer $v(x)$ of Lipschitz constant $L$ gives

$$D(t)=\mathbb E[\ell\cos(tz)],\qquad 0\le\ell=\tfrac12\|v(x)-v(y)\|^2\le\min(2,L^2z^2/2).$$

For $0<a\le1/2$ sample $|k+a|$ on both sides of the integer grid. Negative times merely denote equal positive readings by evenness. Define the following sums, with weights adding to $n$,

$$T_n(a)=\sum_{|k|<n}(1-|k|/n)D(|k+a|),\qquad b_n=T_n(0).$$

If $D(k)=0$ for every positive integer, then $b_n=D(0)$. We obtain

$$\boxed{\lim_{n\to\infty}T_n(a)=D(0)\cos(2\pi a).}$$

At $a=1/2$ this determines $D(0)$ with reversed sign. At $a=1/4$ the limit vanishes for every such hidden record. This alone does not imply each quarter-offset reading vanishes. The example below achieves that stronger property.

## Finite bound

Set $B=\max(\pi,A-2\pi)$, $c=\cos(2\pi a)$ and

$$C=\max\{8L^2\pi^2,\ 2\pi^2/(1-B/(2\pi))^2\}.$$

Then for any spectrum in the width range, including nonzero integer contrasts,

$$|T_n(a)-c b_n|^2\le b_n C/n.$$

To see this, use $K_n(z)=|\sum_{j=0}^{n-1}e^{ijz}|^2$ and $e=\cos(az)-c$. Pairing positive and negative indices gives $T_n(a)=\mathbb E[\ell K_n\cos(az)]/n$ and $b_n=\mathbb E[\ell K_n]/n\ge0$. The geometric series gives $K_n\sin^2(z/2)\le1$. We claim $\ell K_n e^2\le C$.

* For $|z|\le\pi$, use $|e|\le2$ and the pointer bound. The chord estimate of ActionMark gives $|z|\le2\pi|\sin(z/2)|$.
* Otherwise put $u=|z|$. We have $|u-2\pi|\le B<2\pi$ and $|e|\le |u-2\pi|$ by the cosine Lipschitz bound. Apply the same chord estimate centred at $2\pi$ and use $\ell\le2$.

Cauchy–Schwarz with weight $\ell K_n/n$ proves the bound. For exact hiding and $D(0)>0$, some offset contrast must be nonzero once $n>C/(D(0)c^2)$, provided $c\ne0$. For actual readings, a uniform error $\eta$ in each contrast can add up to $n\eta$ in the sum. Arbitrarily long accumulation at fixed error is not guaranteed to recover the contrast.

## Sharp width for general return laws

Take equal spectral weights on one mass phase at zero and a uniform band $[g,g+2\pi]$ with $g>0$. A common positive offset is immaterial. Mark the two components by orthogonal pointers, smoothly joining them across the unused gap. As in ActionMark this can be a function of delay. The full contrast is

$$D(t)=\tfrac12\cos((g+\pi)t)\frac{\sin(\pi t)}{\pi t}.$$

The cross term vanishes at every positive integer. Since the gap can be arbitrarily small, the infimum width for hiding an informative record across **unrestricted** return laws is exactly $2\pi$ by the previous lower bound. Attainment at the endpoint is not asserted. At $g=\pi$ the spread is $3\pi$, all quarter offsets vanish, and $D(1/2)=-1/\pi$.

In the coherent shell model with serial crossing, this makes the infimum spacing for such unrestricted hidden records exactly $\sqrt{6\sqrt3\pi}\,t_P$. Indeed the [shell schedule](ACTION_APERTURE.md) requires $\Delta^2\ge3\sqrt3 A\,t_P^2$, and every strict inequality permits the spectrum at radius $\Delta/\sqrt3$ in geometric units with an appropriate common mass shift. Offset tests are alternative externally timed probes. We do not require a second shell crossing within a fraction of the original tick.

The unmarked probability in this example is $1/4$ at all positive integer ticks. It cannot supply the prescribed reciprocal return. For that narrower question the one-to-two-turn existence gap remains. The offset test still applies conditionally to any such record below two turns.

## Verification

Lean checks the two region estimates using ActionMark, the finite weighted inequality, trigonometric steps, detection implication and finite error algebra. The integral representation, limit, example and infimum argument are written proofs. Python compares direct spectral sums with the shifted sums in 500 windows and checks 768 whole ticks and 513 quarter offsets of the example.

~~~bash
python3 -B checks/shared-clocks/check_action_offset.py
d=$(mktemp -d)
cp checks/shared-clocks/Action{Mark,Offset}.lean "$d/"
cd lean/mathlib
lake env bash -ec 'export LEAN_PATH="$1:$LEAN_PATH"; cd "$1"; lean -j1 -DwarningAsError=true -o ActionMark.olean ActionMark.lean; lean -j1 -DwarningAsError=true ActionOffset.lean' _ "$d"
~~~
