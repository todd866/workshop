# When does a common action follow from exchange?

[Lean proof](ActionExchange.lean) · [Shared memory control](ACTION_SHARING.md) · [Static observers](ACTION_BAND.md)

Sharing a reset did not select a common action. Here a different assumption does force a common **ratio** of energy gap to angular frequency. The assumption concerns which configurations are populated. We do not derive that population law or a numerical value of Planck's constant.

## Two clocks in a static region

Consider two families of independent two-state sites, with local positive energy gaps $E,F$, local positive angular rates $u,v$ and positive lapses $N,M$. Use one static time coordinate. The proper times obey $d\tau_1=N\,dt$ and $d\tau_2=M\,dt$. The static Killing field at either site is its lapse times the observer's unit four-velocity. Thus contracting momentum with the negative Killing field multiplies local energy by the same factor that converts the local phase rate to coordinate rate. Ignore interactions at the beginning and end of a swap, backreaction and changes in the supporting apparatus.

Write

$$x=\frac{Nu}{Mv},\qquad y=\frac{NE}{MF}.$$

We initially treat rates as independent oscillator labels. Calling them the Bohr frequencies of a standard quantum Hamiltonian would already impose the relation we want to examine.

## A reversible test on a large space of configurations

Use $k$ sites of the first family and $m$ of the second. Compare two particular strings in the $2^{k+m}$ dimensional state space. One excites exactly the first family, the other exactly the second. Exchange those two basis vectors and fix every other vector. This permutation is unitary. It is a driven operation when the energies differ. It does not commute with the free energy operator in that case.

Assume diagonal preparations in which the two string probabilities are proportional to $f(kx)$ and $f(m)$ with a common positive factor and strictly decreasing $f$. A consistent example uses independent excitation odds $\exp(-t x)$ and $\exp(-t)$ for $t>0$. The factor is the all-ground probability. This example prescribes one common bias per unit of aggregate phase rate. No energy gap enters it.

The expected energy drop divided by $MF$ and by the common probability factor is

$$W=[f(kx)-f(m)](ky-m).$$

A positive value is available to an ideal work reservoir. The stored energy alone does not pay for repeatedly preparing the strings. The swap is reversible, and a second application undoes the gain.

**Lean result.** No such swap lowers mean energy for any positive integer $k$ and any nonnegative integer $m$ if and only if

$$\frac E u=\frac F v.$$

For fixed $k$, test the nearest integers strictly below and above $kx$. The energy ordering must fit between them. Hence

$$|y-x|\le 1/k,\qquad \left|\frac{E/u}{F/v}-1\right|\le\frac1{kx}.$$

The finite bound needs only those two comparisons even though the Lean premise permits all $m$. Taking arbitrarily large finite bundles forces equality. Both lapse factors cancel. This also works for irrational rate ratios. With access to these comparisons along a connected network, equality propagates along every finite path. Disconnected components can retain distinct scales.

## What finite access hides

Set $x=1$ and $y=101/100$. Every comparison with $k\le100$ passes, even if $m$ is unrestricted. At $k=101,m=102$, the first string has lower aggregate rate but higher energy, yielding

$$W=[f(101)-f(102)]/100>0.$$

This is a sharp threshold in the **first** bundle count for this example. The two strings occupy 203 sites in the witness. We make no lower bound claim about arbitrary measurement protocols. For exponential bias the probability difference can be extremely small.

## What would make this a physical selection law?

* With populations decreasing in energy instead, the analogous expression is $[f(ky)-f(m)](ky-m)\le0$ for any rates. This control removes the inference. Common phase bias is doing real work.
* Scaling all gaps together preserves $y$. Even perfect exchange access cannot identify the common value. The ratio here is a transition gap per angular rate, distinct from the individual classical actions in the reset competition.
* This is a restricted passivity test. It does not prove that selection eliminates populations offering work, that the swaps can be implemented at negligible cost, or that an underlying substrate gives rise to the metric or Hilbert space.

The comparison adapts the many-copy activation argument of [Skrzypczyk, Silva and Brunner](https://arxiv.org/abs/1412.5485). Its additional content here is the explicit rate-versus-gap hypothesis, static lapse cancellation, finite resolution bound and counterexample. No priority claim is made.

Lean proves the scalar swap identity, sign and order equivalence, finite and unlimited comparisons, static cancellation, exact witness, energy control, global rescaling and exponential identities. The geometry, basis permutation, product preparation and connected-network interpretation are written arguments.

From the Workshop root with Mathlib built

~~~sh
cd lean/mathlib
lake env lean -j1 -DwarningAsError=true ../../checks/shared-clocks/ActionExchange.lean
~~~
