# How many bits can a shell write in one crossing?

[Lean](ActionWords.lean) · [Exact checks](check_action_words.py) · [Clock readings](ACTION_TICKS.md)

One periodic clock with $K$ distinguishable phases carries at most $\log_2 K$ bits in a single reading. Here we ask a different question. An external controller chooses an arbitrary $n$-bit word and must write it reversibly in a fixed interval $T$. How much mean excitation energy must the writer support?

**For the phase encoding below, the answer depends on how many sites each interaction can touch.** A single collective interaction can implement exactly the same final unitary as many separate terms.

## The same states from two energy spectra

Begin with the uniform superposition over $n$ binary sites labelled by $y$. For word $x$ the target amplitude is

$$2^{-n/2}(-1)^{\sum_i x_i y_i}.$$

This is the familiar [Bernstein–Vazirani phase encoding](https://cs.uwaterloo.ca/~breic/teaching/2010qic710/2010-09-30%20Lecture%206%2C%20Bernstein-Vazirani%20%26%20Simon%27s%20algorithm.pdf). Distinct words are orthogonal. In fact each final state is a product of local plus and minus states, so a local change of basis reads the bits. The protocol addresses whole words from a prepared blank. It does not promise random-access overwriting in a populated memory.

Use a constant diagonal Hamiltonian with entries $\pi\hbar k_x(y)/T$ for nonnegative integers $k_x(y)$. Standard quantum evolution gives the sign $(-1)^{k_x(y)}$. The mean energy is measured in the uniform input, with the chosen zero reference. It is conserved during each pulse and is not heat.

* Separate terms use $k_x(y)=\sum_i x_i y_i$. The all-ones word costs $n/2$ units of $\pi\hbar/T$ on average.
* A collective term uses that sum modulo two. The identical phases now cost exactly half a unit for every nonzero word. The controller must supply a word-dependent parity interaction of potentially unbounded order.

These statements concern the spectrum during the pulse. Adding idle zero-energy states alone does not implement a write. Uncharged preparation, choice of Hamiltonian, switching, spatial routing, readout, retention and reset all lie outside the budget.

## Why bounded interaction size restores a bit bound

Consider the all-ones write. Suppose its dimensionless diagonal generator decomposes as a sum of nonnegative real terms, each depending on at most $d$ of the binary sites. Terms may overlap and have arbitrary strengths. The sum must implement the exact target sign at every basis label.

Flip one coordinate of $y$. The target sign changes, so the two integer energies differ by at least one. Only terms containing that coordinate can contribute to the difference. Their nonnegativity bounds its magnitude by their sum at the two endpoints. Summing over all coordinates and labels counts each term at most $2d$ times. Lean's **locality** proves

$$n\,2^n\le 2d\sum_y k_x(y),\qquad
\overline E T\ge\frac{\pi\hbar n}{2d}.$$

For $d$ dividing $n$, partition the sites into equal blocks and use a parity term on each block. Every active block costs half a unit, attaining the worst-case bound. The general block construction is a written argument. Exact enumeration checks all 36 pairs $1\le d\le n\le8$, including unequal final blocks. Lean proves the two extreme encodings agree, their orthogonality and collective cost, a separate additive lower bound, the general locality inequality and the shell implication.

## A conditional bound on writable bits

At the [fastest fixed-mass shell](ACTION_SHELL.md) in units $G=c=1$, take $R=3M$, lapse $N=1/\sqrt3$, $T=R/N$ and mean excitation allowance $fM$ measured at infinity. The theorem **shellBits** combines the inequality with the shell geometry to give

$$n\le\frac{2dfN R^2}{\pi\hbar}.$$

For fixed $d$ this is an area bound on actual binary word length in this model. With $d=n$ it stops bounding word length. The missing resource is the collective control available per crossing. Interaction order is distinct from spatial range. The shell supplies a duration, with no derivation that such a Hamiltonian can be engineered within that time.

This result does not bound all encodings, general noncommuting dynamics, or entropy in a gravitational region. It assumes $\hbar$ and does not recover the black-hole entropy coefficient.

## Reproduce

From Workshop with Mathlib built

~~~bash
python3 -B checks/shared-clocks/check_action_words.py
d=$(mktemp -d)
cp checks/shared-clocks/Action{Budget,Response,Period,Shell,Ticks,Words}.lean "$d/"
cd lean/mathlib
lake env bash -ec 'export LEAN_PATH="$1:$LEAN_PATH"; cd "$1"; for f in ActionBudget ActionResponse ActionPeriod ActionShell ActionTicks ActionWords; do lean -j1 -DwarningAsError=true -o "$f.olean" "$f.lean"; done' _ "$d"
~~~
