# How precise must the volume clock be?

[Uncut model](CLOCK_UNCUT.md) · [Preparation](CLOCK_DURATION.md) · [Lean scalar checks](ClockJitter.lean) · [Radial test](clock_jitter.py) · Results

Take the late torus family after removing the level cutoff at each finite population. The same equal superposition starts both evolutions. Write $a$ for log expansion, $A$ for the nominal endpoint and $w$ for the width of a uniform, unrecorded endpoint in $[A,A+w]$. Average the density operators separately before taking trace distance. Only final oscillator measurements are available. No endpoint tag, auxiliary clock or intermediate observations are supplied.

Define
$$
 f_b(a)=\sqrt{1+b e^{2a}},\qquad
 \theta_b(A)=\int_0^A\frac{9 b e^{-4a}}{f_b(a)}\,da,\qquad
 \gamma=f_{1/4}-f_{1/12},\qquad \Delta=\theta_{1/4}-\theta_{1/12}.
$$
For $C=6H_b^{-2}\to\infty$ and fixed $A>0$, the optimal trace distance for this preparation tends to
$$
 \boxed{
 \begin{cases}
 |\sin(\Delta(A)/2)|\,|\operatorname{sinc}(\gamma(A)\lambda/2)|,
     & Cw\to\lambda<\infty,\\
 0, & Cw\to\infty,\quad w\text{ bounded}.
 \end{cases}}
$$
Here $\operatorname{sinc}(x)=\sin(x)/x$ with value one at zero. At $A=0.1$ the sharp-endpoint limit is about 0.05252. The first zero occurs at $Cw\simeq67.66$. The zeros and revivals depend on uniform averaging. The scale $1/C$ comes from the relative generator gap. A known endpoint can instead be used to choose the measurement.

## 1. Concentration along the bare evolution

The family has $N\to\infty$, $r=6N\omega/C^2\to1/12$ and $C/N\to\infty$. Work on any fixed compact interval of nonnegative $a$. For branch $j_0=0$ or $N$ put $b_N=r(1+2j_0/N)$. Change variables by writing the bare wave function as $e^{Na/2}\phi(e^a q)$. In this frame its generator is $F+B$, with
$$
 F=C\sqrt{1+r e^{2a}(1+2j/N)},\quad
 B=i(K_+-K_-),\quad K_+=\tfrac12\sum_i (a_i^\dagger)^2,\quad K_-=K_+^* .
$$
Here $j$ is total number for the initial oscillator basis and $a_i$ denotes a lowering operator. The branch starts from a lowest vector annihilated by $K_-$. Its normalised successive raises form a ladder $k\ge0$, $j=j_0+2k$. The upward coefficient is $c_k=\sqrt{(k+1)(k+s)}$, $s=j_0+N/2$, by $[K_-,K_+]=j+N/2$ and induction. In this frame
$$
 Z=W/C^2=(r e^{2a}/N)(j+N/2+K_++K_-).
$$

First cut the ladder at $k=L$. For $M_k=1+k/N$ and any positive integer $p$, the derivative of $\langle M^p\rangle$ in absolute value is bounded by a constant depending only on $p$ times $\langle M^p\rangle$. Indeed $F$ commutes with $M$, and the edge coefficient is bounded by
$c_k(M_{k+1}^p-M_k^p)\le 2NM_k\,p(2M_k)^{p-1}/N$.
Use twice the product of adjacent moduli bounded by their squared sum. All fixed moments therefore stay bounded uniformly in $N,L$.

For fixed $N$ undoing the dilation in the finite solution leaves a residual in the original equation of norm $c_L|\phi_L|$, tending uniformly to zero by the moment bound with $p>2$. The finite vectors are Schwartz functions. Comparing with the uncut unitary evolution by differentiation of the squared difference bounds the error by the integrated residual. Thus the moment bounds pass to the actual bare solution.

Let $g=C f_{b_N}$. At finite cutoff the mean of $F+B-g$ starts at zero and has derivative $\langle F'-g'\rangle\le2\langle F-g\rangle$, since $F'=F-C^2/F$ and $F\ge g\ge C$. The first moment controls $|\langle B\rangle|=O(N)$ by the same adjacent-pair inequality. Gronwall gives $\langle F-g\rangle=O(N)$ uniformly, which passes to the uncut state. At $k/N\ge\delta>0$, $(F-g)/C$ is bounded below by a positive constant independent of large $N$. Thus $k/N$ tends to zero in probability, uniformly in $a$. The higher moments give convergence in every fixed finite moment by splitting the tail.

Write $\psi$ for the bare branch back in the original coordinates, $X=G_0/C$, $f=f_b(a)$ and $z=b e^{2a}/2$ with $b=\lim b_N$. We have
$$
 \|(X-f)\psi\|+\|(Z-z)\psi\|=o(1),\qquad \|Z^2\psi\|=O(1).
$$
Indeed the off-diagonal terms have squared norms bounded by constants times the expectation of $(k/N+1/N)(1+k/N)$, and two applications grow at most quadratically in $M$. The same band estimate gives $\|Zv\|\le c\|Mv\|$ in the dilation frame for an interval-dependent constant $c$.

## 2. The interaction becomes a branch phase

Set $Y=G_K/C$, $d=36e^{-6a}/C$, and
$$
 Q=C(X^2-Y^2)=36e^{-6a} Z(I+dZ)^{-1},\quad q=36e^{-6a}z .
$$
Then $\|(Q-q)\psi\|=o(1)$ by the inverse error bound $0\le Z-Z(I+dZ)^{-1}\le dZ^2$ in spectral calculus. Also $\|(Y-f)\psi\|=o(1)$, since $Y^2=X^2-Q/C$ and the preceding moment control gives $\|(X^2-f^2)\psi\|=o(1)$.

For each fixed population $Q$ is bounded, and $X,Y\ge I$. The root difference acts by
$$
 (G_0-G_K)\psi=\int_0^\infty e^{-tY}Qe^{-tX}\psi\,dt .
$$
To see this, differentiate $e^{-tY}(G_0-G_K)e^{-tX}\psi$ in weak matrix elements on the common squared-operator domain and integrate. The end term vanishes by exponential decay. The domain is common because the squared operators differ by a bounded potential at fixed population.

For fixed $t$, replacing $e^{-tX}\psi$ by $e^{-tf}\psi$ inside $Q$ costs $o(1)$ in norm. Indeed $Q$ is bounded relative to $Z$ uniformly, and $M(e^{-tX}-e^{-tf})\psi$ tends to zero by the diagonal concentration with higher moments. The integrand is dominated by a common constant times $e^{-2t}$ by the same $M$ bound. Replacing $Q\psi$ by $q\psi$ and then $e^{-tY}\psi$ by $e^{-tf}\psi$ is justified by the norm estimates above. All errors are uniform on the compact expansion interval. Integration yields
$$
 \|(G_0-G_K-\theta_b')\psi\|=o(1),\qquad \theta_b'=q/(2f).
$$
Consequently $e^{i\theta_b(a)}\psi(a)$ solves the coupled equation up to a uniformly vanishing residual. Unitarity again gives vanishing norm error. This argument follows just two prepared branches. It makes no claim of operator-norm convergence on arbitrary inputs.

## 3. Losing the endpoint

For bare low and high branch vectors $l,h$ let $T=|l\rangle\langle h|$. Section 1 gives $T'=iC\gamma T+o(C)$ in trace norm, uniformly. By Section 2 the difference of the two densities is
$$
 \tfrac12[(e^{-i\Delta}-1)T+\text{adjoint}]+o(1)
$$
in trace norm. The diagonal branch terms cancel asymptotically. On $w=O(1/C)$ the integrating factor gives $T(A+u)=e^{iC\gamma(A)u}T(A)+o(1)$ uniformly for $0\le u\le w$, using bounded $\gamma'$ and $Cw^2\to0$. Average the exponential and use orthogonality of $l,h$. Half the trace norm equals half the modulus of the averaged complex coefficient. This proves the first case, including exact timing.

For $Cw\to\infty$, substitute $T=T'/(iC\gamma)+o(1)$ and integrate by parts against $e^{-i\Delta}-1$. The gap is bounded away from zero and the weight divided by the gap has bounded derivative. The averaged norm is $O(1/(Cw))+O(1/C)+o(1)$. This rules out recovering the effect by a better final measurement on the same input. A distribution with atoms, a retained time record, different preparations or active tracking requires separate analysis.

## Checks

Six Lean statements cover scalar inequalities and identities. The evolution, concentration and trace-norm arguments are analytical. The NumPy script checks the averaging factor and compares two truncations of the moving radial evolution at $A=0.1$. It uses $r=1/12,C=24N^{3/2}$, the asymptotic scaling without torus rounding. These are finite diagnostics. The volume clock, the choice of interaction and the input superposition are supplied. This calculation does not establish a fundamental limit on clock manufacture or derive time itself.

[Exchange reference](CLOCK_SWAP.md) matches the bare branch energies and tests differential clock loading with an endpoint-independent observable.
