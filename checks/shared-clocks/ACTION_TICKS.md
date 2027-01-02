# Can a quantum clock change the fastest shell radius?

[Lean](ActionTicks.lean) · [Checks](check_action_ticks.py) · [Static shell](ACTION_SHELL.md)

At fixed exterior mass the fastest serial light crossing occurs at $R=3M$. Add a periodic quantum clock with a limited mean energy. If the clock must distinguish sufficiently many readings, a whole interval of radii ties for the fastest productive schedule.

## What the clock must do

Use $G=c=1$ and time measured at infinity. One receiver response interval lasts $1/w$. Require one full cycle of an independent reversible clock over this interval, with $K\ge2$ equally spaced, mutually orthogonal states. These are possible local readings. They need not be transmitted across the shell or reset separately. A separate test budget $C$ bounds the clock's mean excitation energy. We assume tunable spectra, negligible backreaction and no overhead for preparing or interrogating the clock.

For the finite periodic model take nonnegative integer harmonic labels $n_i$, probabilities $p_i$ and excitation energies $2\pi\hbar w n_i$. In a pure state the overlap with the initial state after $j$ steps is

$$\sum_i p_i z^{j n_i},\qquad z=\exp(-2\pi i/K).$$

Time translation makes pairwise overlaps depend on the step difference. Lean starts with these overlaps written modulo $K$ and an arbitrary primitive root. The identification with unitary evolution is an input. This is a special case of the distinct-state bounds studied by [Norman Margolus](https://arxiv.org/abs/2111.00297).

The discrete Fourier sum in **uniform** forces probability $1/K$ in every residue class. Higher harmonics in the same class cost energy while leaving the sampled evolution unchanged. The mean label is at least $(K-1)/2$. Equal weights on labels zero through $K-1$ attain the bound. Thus a clock exists in this family exactly when

$$\pi\hbar(K-1)w\le C.$$

This assumes the quantum relation between energy and frequency, including $\hbar$. It cannot establish the origin of that constant.

## Two limits on the same response interval

Keep the previous shell's serial centre-to-shell crossing, lapse $N$, ten response intervals per season, and reset price of 12/25 of the receiver's energy per interval. The two budgets are separate. The best member's reproduction credit per unit time at infinity is

$$\Gamma_{\max}=\frac7{25}\min\left(\frac NR,\frac C{\pi\hbar(K-1)}\right).$$

**frontier** gives both bounds. **plateau** supplies the uniform spectrum and five-attempt schedule attaining them. This is algebraic attainability under the stated rules. There is no proof that coupling the two physical devices preserves either ideal response.

At fixed $M$, $N/R=N(1-N^2)/(2M)$ peaks at $1/(3\sqrt3 M)$. When the quantum rate cap is strictly below that peak, every shell with crossing rate at least the cap ties. For $M=1$ and cap $9/50$, 241 of 800 sampled lapses tie, including $1/2$ and $3/5$. A cap of 1 leaves just one grid winner. The rational grid checks are independent of the floating-point overlap checks for small spectra.

## Why the area count is not a memory entropy

At $R=3M$, insist on full crossing speed and allocate $C=fM$. Then **areaCap** gives

$$K-1\le \frac{f N R^2}{\pi\hbar}.$$

This bounds the count of distinguishable phases per cycle. One reading from a uniform clock has $\log_2 K$ bits of label information. A clock with 1,024 phases gives ten bits, not 1,024 independent bits. The derivation establishes neither a holographic entropy law nor irreversible storage of the successive readings. If the cycle may take longer, this fixed-speed count need not hold.

## Reproduce

From Workshop with Mathlib built

~~~bash
python3 -B checks/shared-clocks/check_action_ticks.py
d=$(mktemp -d)
cp checks/shared-clocks/Action{Budget,Response,Period,Shell,Ticks}.lean "$d/"
cd lean/mathlib
lake env bash -ec 'export LEAN_PATH="$1:$LEAN_PATH"; cd "$1"; for f in ActionBudget ActionResponse ActionPeriod ActionShell ActionTicks; do lean -j1 -DwarningAsError=true -o "$f.olean" "$f.lean"; done' _ "$d"
~~~
