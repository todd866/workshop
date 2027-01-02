# Can log-prime oscillators carry an AdS₃ scalar record?

[Lean](AdSPrime.lean) · [Checks](check_ads_prime.py) · [Wave reconstruction](ADS_WAVE.md) · [Static disk](ADS_MODES.md)

**Yes, as an explicit classical projection.** A relative phase supplies the entire integer frequency ladder. Independently conserved amplitudes can carry a countably infinite field profile. The price of this exact match is that the independent prime phase drifts disappear from that profile.

## The map

Let $X_p(\tau)=e^{i\tau\log p}X_p(0)$ for distinct primes. On square-summable sequences this is a reversible norm-preserving group, since each factor has unit modulus and negating the parameter inverts it. The parameter orders the group action. A preferred physical time or direction has not been derived.

Use unit clock coordinates initially equal to one at 2 and 3. Their ratio $U=X_2/X_3=e^{-it}$ gives $t=\tau\log(3/2)$ modulo $2\pi$. Other initial phases shift the origin. A whole turn cannot be counted from this ratio alone. For each angular mode $(k,\sigma)$, $k\ge0$, $\sigma=\pm1$ with zero counted once, reserve four other distinct prime coordinates. Form

$$a_{k,\sigma}=|X_i|-|X_j|+i(|X_l|-|X_m|).$$

These coefficients are invariant along the orbit. Given any complex coefficient, using positive and negative parts of its real and imaginary components as the four magnitudes realises it with total squared magnitude exactly $|a_{k,\sigma}|^2$. This follows mode by mode from **onto**. Summing gives finite total squared norm for any square-summable target, plus two units for the clocks. Conversely the sum of squared output magnitudes is bounded by the input sum since $(b-c)^2\le b^2+c^2$ for nonnegative magnitudes. This is norm accounting. Frequency-weighted Hamiltonian energy would require a separate summability condition.

Read the complex field

$$\Phi(\tau,r,\phi)=(1-r^2)\sum_{k,\sigma} a_{k,\sigma}\, r^k U^{k+2} e^{i\sigma k\phi}.$$

**record** proves the single-mode factorization. The countable extension is a written argument by absolute convergence in the interior, using Cauchy–Schwarz and $r<1$. This is an equivariant projection: evolving the prime system and then reading the field gives the same answer as advancing the recorded scalar modes by $t$. The rescaled boundary limit exists in angular $L^2$. Its Fourier coefficients are $a_{k,\sigma}e^{-i(k+2)t}$.

This is precisely the complex positive-frequency, zero-radial-overtone sector of the massless scalar in [Hamilton et al., Eq. (4)](https://arxiv.org/pdf/hep-th/0606141) at $d=\Delta=2$, with $r=\sin\rho$. The [companion proof](ADS_WAVE.md) shows how both orientations of these radial profiles determine the normalized AdS wave operator in a specified class. The [disk calculation](ADS_MODES.md) gives the same spatial metric after a radial change of variables. The oscillator map supplies classical solutions. It is neither a quantum isometry nor a reconstruction of a CFT operator algebra.

## A restriction on what can move independently

For a finite-support rational vector $v$, let $\lambda(v)=\sum_p v_p\log p$. This is injective by the repository's [prime independence theorem](../../lean/mathlib/Unification/PrimeTorusBridges.lean). Use integer labels for single-valued products of phases. Rational labels need a lift. If a finite product has exactly the rate $(k+2)\lambda(v)+\sigma k\lambda(w)$, **forced** gives its entire label:

$$m_{k,\sigma}=(k+2)v+\sigma k w.$$

Take the union of the three finite supports for each application. At fixed angle $w=0$, all these labels lie on one line. If the angular origin moves with a second beat, the labels span at most two directions. The two orientations at $k=1$ recover both generating labels by sum and difference. This is a restriction on exact finite products of phase coordinates. It is not a bound on the number of independent initial amplitudes, the rank of arbitrary nonlinear processing or the number of spatial dimensions.

A useful negative control is to change all non-clock phases while keeping magnitudes fixed. The entire recorded field stays identical. To make those phase differences affect a later record requires a further coupling, a changed measurement or departure from this exact projection. None is included here. The choice of clock pair, coefficient registers, angular basis and radial envelope are supplied. No selection of that architecture or irreversible chronology follows.

## Verification

Nineteen Lean declarations check prime rate rigidity, phase transport, reversibility and amplitude encoding. The infinite assembly and dictionary are written deductions. The Python control evolves 128 mode slots (including both sign tests at zero) at 17 parameter values, then checks restoration and the predicted field coefficient.

~~~sh
python3 -B checks/cut-readout/check_ads_prime.py
cd lean/mathlib
lake env lean -j1 -DwarningAsError=true ../../checks/cut-readout/AdSPrime.lean
~~~
