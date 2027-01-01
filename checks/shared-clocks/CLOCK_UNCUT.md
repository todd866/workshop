# Removing the oscillator cutoff and reading the collective phase

[Duration estimate](CLOCK_DURATION.md) · [Model and budget](CLOCK_BUDGET.md) · [Scalar checks](ClockUncut.lean) · [Numerical control](clock_uncut.py) · Output

The positive-root model has a unique unitary evolution on the full oscillator Hilbert space at each fixed finite population. The finite energy-level cutoffs converge to it. In particular the distance lower bound of 0.00000163 at log expansion $10^{-5}$ survives. A specified binary measurement has a probability shift of at least 0.000001625. The proof below concerns the reduced gravitational model only.

## Construction without a top oscillator level

Fix $N,C,\omega>0$ with $N$ integral. On $L^2(\mathbb R^N)$ take
$$
 U=6\sum p_j^2,\quad W(a)=6e^{4a}\omega^2\sum q_j^2,\quad
 R(a)=U+W(a)+C^2(I+d(a)W(a)/C^2)^{-1},\quad G(a)=\sqrt{R(a)}
$$
with $p_j=-i\partial_{q_j}$, $d=d_0e^{-6a}$, $0\le d_0<1$, on a fixed interval $0\le a\le A$. The bare theory sets $d_0=0$. Write $H=U+W(0)$ and $P_J$ for the box of number levels through $J$ per amplitude. Form $R_J$ inside that box by compressing **before** the inverse as in the budget note and extend by zero outside. Set $G_J=\sqrt{R_J}$. This gives identity evolution on the complement.

Finite Hermite sums are an operator core for $W(a)$ and $U+W(a)$. Indeed compactly supported smooth functions are cores by cutoff and smoothing for multiplication and the harmonic oscillator (the latter also follows by cutting off its dilated Hermite eigenfunctions). Such functions have Hermite coefficients decaying faster than every power by applying powers of $H$. The matrices of both quadratic operators have finitely many bands with at most linear growth, giving graph convergence of their Hermite expansions. The bounded inverse term preserves the oscillator core. The common square-root domain is $V=D(H^{1/2})$ by form equivalence, with the same finite sums dense in form norm.

For each fixed $a$, $W_J=P_J W P_J$ agrees with $W$ eventually on each finite sum. Thus $(1+cW_J)^{-1}$ converges strongly for $c>0$ by testing on the dense range of $1+cW$ applied to the core and using contraction. This also handles the inverse term with an extra $P_J$ for the zero extension, including $d=0$ directly. Consequently $R_Jv\to Rv$ on the core. The same dense-range argument gives strong convergence of $(1+R_J)^{-1}$. Polynomial approximation on $[0,1]$ then gives strong convergence for the capped root $\sqrt{\min(R_J,L)}$ viewed as a continuous function of that resolvent. For finite $v$, the squared tail error is at most $\|R_Jv\|^2/L$ by the scalar spectral inequality, uniformly bounded by a constant times $1/L$. Thus $G_Jv\to Gv$. Moreover $\|G_J(a)v\|^2\le e^{4A}\langle v,Hv\rangle+C^2\|v\|^2$ for finite $v$, since $P_J$ commutes with $H$.

## Why the time-dependent evolution converges

Pointwise resolvent convergence alone would leave a gap. For finite initial data at any $s$ and $J$ containing the data, evolve by $i\psi_J'=G_J\psi_J$. Inside the box
$$
 H\le R_J,\qquad 0\le R_J'\le (4+2d_0)R_J .
$$
Indeed the derivative is $4W_J+2dW_J(I+dW_J/C^2)^{-2}$. The state derivatives cancel in the expectation of $R_J$, so its expectation stays bounded by a common $B$ in either direction on the interval. This gives both a Lipschitz constant $\sqrt B$ and a bound $B/L$ on squared norm above $H$-energy $L$. Each low-energy subspace has finite rank. Compactness at each point and equicontinuity give a uniformly convergent subsequence.

Every limit $\psi$ has $\langle H\rangle\le B$ by the finite spectral sums. Test the integrated equation against finite $v$ and use dominated convergence on $\langle G_J(a)v,\psi_J(a)\rangle$. The limit is $\langle v,G(a)\psi(a)\rangle$. The vector $G(a)\psi(a)$ is measurable by these coefficients in the countable Hermite basis and bounded by form equivalence. The weak identities therefore give the vector integral equation and the strong differential equation almost everywhere. The squared norm of the difference of any two such solutions has derivative zero by self-adjointness, proving uniqueness. Every subsequence has the same limit.

By density and unitarity this gives strong convergence on arbitrary vectors, uniform in the endpoint for fixed start. Passing products in the finite composition and inverse identities gives a unitary propagator. Approximation in $V$ extends the differential assertion to initial data in $V$ using the same uniform form estimates. For general Hilbert data only norm convergence is needed.

For fixed start this convergence is also uniform on inputs with mean $H$ bounded by $E$, even with an untouched reference. On the finite spectral subspace through $L$, strong convergence is operator-norm convergence with error $e_J(L)$ unchanged by tensoring with identity. The remaining vector has norm at most $\sqrt{E/L}$, so the total error is at most $e_J(L)+2\sqrt{E/L}$. Purify mixed inputs and take $J$ large after choosing $L$. The budget upper bound passes by projecting and normalising the input, whose energy converges by spectral summability. No rate uniform in $N$ is asserted. First remove the cutoff at each population, then take the late family in the duration note.

## A fixed two-outcome test

Let $l,h$ denote the uncoupled final all-low and all-high branch vectors. They remain orthogonal by individual parity. Use
$$
 Y=-i|l\rangle\langle h|+i|h\rangle\langle l|,\qquad E_+=(I+Y)/2 .
$$
The measurement uses only the bare reference dynamics. It gives a fair coin off the two-dimensional subspace. For the equal positive superposition the bare expectation of $Y$ is zero. Write $z_r=x+iy$ and $z_{3r}=u+iv$ for the overlaps in the duration note, with the coupled vectors in the bras. The coupled expectation is $yu-xv$. At $A=10^{-5}$ we have $x\ge1-1.49A$, $|y|\le1.49A$, $|u|\le1$, and $v\le-1.816A$. Hence
$$
 \Delta\Pr(+)\ge \tfrac12[(1-1.49A)1.816A-1.49A]\ge0.000001625 .
$$
Changing the input relative sign reverses the shift. Dephasing the initial branches removes this particular shift exactly at every cutoff and in the limit. For either dynamics, tracing out even one amplitude eliminates the cross term between the branches because that amplitude lies in orthogonal parity sectors. Thus no proper subsystem distinguishes the two input signs even after evolution. Other local measurements might still distinguish the two theories. The joint measurement assumes access across parity sectors and an accurate reference evolution.

## Verification scope

Five Lean lemmas check scalar tail, reference and measurement inequalities. The operator proof is analytical. The NumPy control uses two amplitudes, $C=8$, $\omega=1$, $d_0=0.45$, $A=0.18$, so it probes noncommutation away from the late family. It compares 64 and 128 exponential midpoint steps and checks the dephased score. The model still takes log volume as a clock and retains only the isotropic gravitational sector. This is neither an infinite-species field limit nor a derivation of chronology.

[Endpoint precision](CLOCK_JITTER.md) derives the late branch phase and the effect of unrecorded uncertainty in the final volume.
