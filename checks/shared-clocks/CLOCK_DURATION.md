# A quantum distinction survives a fixed fractional expansion

[Gravitational budget](CLOCK_BUDGET.md) · [Lean scalar checks](ClockDuration.lean) · [Exact margins and illustration](clock_duration.py) · Output

In the finite expanding model of the budget note, every admissible input loses distinguishability along late comparisons with log expansion tending to zero. Here is a converse example for one fixed log expansion $A=10^{-5}$. The output trace distance between the coupled and uncoupled theories is at least **0.00000163** for arbitrarily late starts, uniformly over every finite local oscillator cutoff $J\ge1$. The preparation and volume grow with age. The result gives no age-independent laboratory duration.

## Common preparation

Use the same charge, initial volume and final volume in both theories. Set $K=1$, $V_0=H_b^{-3}$, $a_0=(2H_b)^{-1/3}$ and choose $H_b\downarrow0$ with $1/(a_0 H_b)=2\pi j$ for positive integer $j$, so the torus fits the waves. Then $C=6H_b^{-2}$ and $d_0=6H_b^2$ give $Cd_0=36$. Use
$$
 N=\lfloor a_0/(2H_b)\rfloor,\qquad
 \omega=V_0/a_0,\qquad r=6N\omega/C^2=NH_b/(6a_0).
$$
Take starts late enough that $N\ge4$, $0.08\le r\le1/12$ and $d_0\le10^{-6}$. Compress the **squares** of momentum and position to levels $0,\ldots,J$ per amplitude at frequency parameter $\omega$ before forming the roots. Squaring truncated first powers would change the boundary.

Prepare the equal coherent superposition of all vacua and all first excitations. Each branch separately has initial bare energy fraction $b=r,3r$ respectively, hence at most $1/4$. Individual parities are conserved by both generators. In each branch's sector $g=C\sqrt{1+b}$ is the initial minimum of $G=G_0$ and the input is a minimiser. At log expansion $a$ (the budget note's $\alpha$), $G(a)\ge gI$. We do not require $G_K\ge gI$.

Let $z_b=\langle\psi_K,\psi_0\rangle$ within that sector and $D=G-G_K$. Then $z_b'=-i\langle\psi_K,D\psi_0\rangle$. Orthogonality gives total overlap $(z_r+z_{3r})/2$. Since both moduli are at most one,
$$
 \mathcal T\ge |z_r-z_{3r}|/2 .
$$

## Control the cross term

The budget estimate gives $0\le D\le d(G-CI)$ and, in **either** evolving state,
$$
 \langle G-CI\rangle\le (g-C)e^{4A}/(1-d_0)\le1.0001(g-C).
$$
Thus $|z_r'|\le36(0.041)(1.0001)<1.49$ and $|z_{3r}'|\le36(0.12)(1.0001)<5$ by Cauchy–Schwarz in $D$. In the high branch let $\delta=\psi_K-\psi_0$. Then $\|\delta\|^2\le10A$. Splitting off the scalar $g-C$ gives
$$
 \langle\delta,(G-CI)\delta\rangle
 \le (g-C)10A+2\sum_{i=0,K}\langle G-gI\rangle_i
 \le0.000060 C .
$$
Consequently $|\langle\delta,D\psi_0\rangle|\le36\sqrt{0.000060\cdot0.121}<0.1$. It suffices to lower bound the integral of $\langle D\rangle_0$ in this branch.

## A cutoff-independent lower estimate

Write $R=G^2=C^2I+U+W$, $W=e^{4a}W_0$ and use the positive map
$L(X)=\int_0^\infty e^{-sG}Xe^{-sG}\,ds$ at each $a$. Expanding $(G-D)^2$ gives
$$
 D=L(dW(I+dW/C^2)^{-1}+D^2)
 \ge (d/4)G'-(d^2/C^2)L(W^2).
$$
Here $G'=4L(W)\ge0$ and the inverse estimate is scalar on the spectrum of $W$. This avoids commuting $W$ through $G$.

To control the remainder, $R(0)$ on total oscillator level $j$ has eigenvalue $\rho_j=C^2+6\omega(2j+N)$. The only blocks of $W_0$ connect levels differing by zero or two. Since $0\le W_0\le R(0)$, each block has norm at most $\sqrt{\rho_i\rho_j}$ by positive-form Cauchy–Schwarz. The ratio of connected eigenvalues is at most $1+4/N\le2$. Within each band, domains and images for distinct input levels are orthogonal. Hence $\|W_0R(0)^{-1}\|\le3\sqrt2<6$. From
$\|R(0)f\|\le\|Rf\|+0.0001\|W_0 f\|$
it follows that $\|Wf\|\le12\|Rf\|$. Therefore $W^2\le144R^2$ and $L(W^2)\le72G^3$.

Along the uncoupled branch the state derivatives cancel in the derivative of $\langle R^2\rangle$ because $[G,R^2]=0$. Thus
$$
 \partial_a\langle R^2\rangle_0=8\operatorname{Re}\langle R\psi_0,W\psi_0\rangle
 \le96\langle R^2\rangle_0 .
$$
Since $G\ge gI$, $\langle G^3\rangle_0\le e^{96A}g^3\le1.001g^3$. The remainder in expectation is at most $36d_0\cdot72\cdot1.001\cdot1.12^3<0.004$ everywhere in the window.

## The phase separation

In the all-odd sector the minimum of $R(A)$ is at least $C^2(1+3r e^{2A})$. Indeed the uncompressed one-mode form $p^2+e^{4A}\omega^2 q^2$ has lowest odd energy $3e^{2A}\omega$ by parity-preserving dilation. Restricting its form cannot lower the minimum. Along the uncoupled state $\partial_a\langle G\rangle_0=\langle G'\rangle_0$. Hence
$$
 \int_0^A (d/4)\langle G'\rangle_0\,da
 \ge 9(1-6A)\left(\sqrt{1+3r e^{2A}}-\sqrt{1+3r}\right)
 \ge 1.92 A .
$$
Rationalise the difference, using $3r\ge0.24$, $e^{2A}-1\ge2A$ and both roots below $1.121$. Finally
$$
 -\operatorname{Im} z_{3r}(A)\ge(1.92-0.004-0.1)A,\qquad
 |\operatorname{Im} z_r(A)|\le1.49A .
$$
This gives $\mathcal T\ge0.163A$. Access to coherence between the sectors is assumed. A parity superselection rule or a measurement restricted to branch populations would remove this guarantee. For $J=1$ each branch only gains a phase and dephasing the input makes the output distinction exactly zero.

Seven Lean statements check scalar inequalities. The operator and cosmological arguments are analytical. The script checks rational margins and illustrates the diagonal $J=1$ formulas at representative ratios. Uniform estimates on finite truncations do not prove convergence to a continuum theory. On the bare reference solution the duration is $(e^{3A}-1)t_0$, so even this small fractional expansion costs a growing proper-time interval. No preparation cost, measurement cost, or quantisation of the omitted gravitational modes is included.

[Removing the cutoff](CLOCK_UNCUT.md) proves convergence for each fixed finite population and specifies a binary test for the collective phase.
