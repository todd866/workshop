# Can open channels supply enough distinct Fourier records?

[Lean proof steps](../checks/OpenChannelPacking.lean) · [Numerical controls](../checks/verify_triangle_channels.py)

A particle can travel a long way along a winding channel while two possible histories ending at that particle remain close together. This distinction matters when asking how many reliably distinguishable records a moving fluid can supply.

## Main result

Consider smooth incompressible Navier–Stokes flow on the periodic three-torus with three velocity components depending on two coordinates. The horizontal velocity starts as **two real waves of equal wave number** and receives no horizontal forcing. The vertical component has arbitrary initial data and receives forcing in a fixed spatial Fourier band. Assume $R\ge1$, velocity RMS at most one at all times and bounded time-mean forcing RMS. Both bounds are independent of Reynolds number $R$.

Take the complete record of ordered Fourier triples with frequencies $p,q,p+q$. During a window of length $T=R^{1/4}$ the number $N_\eta$ of mutually separated records satisfies
$$
 \boxed{N_\eta\lesssim R^{125/168}=R^{3/4-1/168}} . \tag{1}
$$
Separation $\eta>0$ is fixed. The constant may depend on it, the forcing band and the mean forcing bound. It is **uniform in wavelength, angle, phases and amplitude ratio**. The two waves can change with R, even approaching parallel directions or the transition from closed cells to open channels.

The usual energy and path estimates below permit order $R^{3/4}$. Formula (1) excludes that order for this family. The exponent is an upper bound with no claim of optimality. The time window is a specified comparison scale. No turbulence spectrum or cascade law is assumed. The proof does not settle the count for a general three-dimensional flow.

## Setting and quantitative test

Use $2\pi$ tori of normalized volume, $S=\sqrt R$, $\nu=S^{-2}$, $T=R^{1/4}$, smooth solutions of $\partial_t u+(u\cdot\nabla)u=\nu\Delta u-\nabla p+f$ with $\nabla\cdot u=0$, $\sup\|u\|_2\le1$ and $\overline{\|f\|_2}\le C$ where overbars denote time means over the crossing. Use the solenoidal choice of f. Write $a=(u_1,u_2)$, $w=u_3$ and $x_h=(x_1,x_2)$. One can work in the frame translating with the horizontal spatial mean, using a for the centered horizontal drift. Keep the mean in the record. Translation cancels in every closed product. Define
$$
 D_a=\nu\overline{\|\nabla a\|_2^2},\qquad D_w=\nu\overline{\|\nabla w\|_2^2}.
$$
Allow a general vertical equation
$$
 (\partial_t+a\cdot\nabla_h+w\partial_3-\nu\Delta)w=b(t,x_h)+e(t,x),
 \qquad B(t)=\|b(t)\|_\infty+\|\nabla_h b(t)\|_\infty,\qquad
 \bar B\le C,\quad E=\overline{\|e\|_2}.
$$
For two-coordinate flow with fixed-band input, $b=f_3$ and $e=0$. Otherwise account for the vertical pressure gradient in the load.

Let J be rotation through a quarter turn, $J(x,y)=(-y,x)$. On each of P intervals take two independent integer rows of a matrix K with equal length n, and fixed phase offsets absorbed in $\theta=Kx_h+\phi$. Define
$$
 H(\theta)=\sin\theta_1+r\sin\theta_2,\qquad
 U(x_h)=n^{-1}J K^\top\nabla H(\theta),\qquad 0\le r\le1 .
$$
A single wave is included by using $r=0$ and its perpendicular as the unused row. Parallel equal-length waves combine to one. The profile remains fixed on its interval and the scalar amplitude can be arbitrary. Take the least squares projection $A(t)=\langle a,U\rangle/\|U\|_2^2$ and set
$$
 \Xi=\overline{n\|a-AU\|_2},\qquad d=T^{-1}+D_a+\Xi.
$$
This projection can only improve a comparison with any other amplitude. Orthogonality gives $\|U\|_2^2=(1+r^2)/2$, hence $|A|\le\sqrt2$ and $n^2 A^2\le2\|\nabla a\|_2^2$ by Parseval. All norms in this statement use the actual flow, including any dependence on the third coordinate.

We will prove
$$
 D_w\lesssim d^{1/21}+P/T+E,\qquad
 \frac{N_\eta}{ST}\lesssim_\eta d^{1/42}+\sqrt{P/T+E}. \tag{2}
$$
In particular, when $D_a,\Xi,E$ vanish in the limit, a description with $P=o(T)$ intervals cannot reach order $ST$. This requires the weighted approximation in $\Xi$. Small unweighted velocity errors at high wave number can have large effects.

### The path estimate

Write $u_p$ for the Fourier coefficients of the complete velocity, including its mean. Use $B_c=(u_p\otimes u_q\otimes\bar u_{p+q})_{p,q}$ with the direct sum Hilbert norm. $N_\eta$ is the largest number of observation times for which all distinct pairs of records differ in this norm by at least $\eta$. Put $Z=\|\nabla u\|_2$.

The projected nonlinear term at p has norm at most $|p|\sum_l |u_l||u_{p-l}|\le |p|$ by divergence form and the energy cap. Differentiating the first leg of the tensor, its squared contribution is at most $\sum_{q,r}2(|q|^2+|r|^2)|u_q|^2|u_r|^2\le4Z^2$ since $p=r-q$. For viscosity use $|p|^2\le |p|(|q|+|r|)$ and bound each of the two array norms by $Z^2$ since any two indices determine the third and every amplitude is at most one. Forcing costs at most $\|f\|_2$ per leg by enlarging the summation to independent triples. The same bounds hold for each leg, also after conjugation. Thus
$$
 (N_\eta-1)\eta\le \int_0^T\|\dot B_c\|
 \le 6ST\sqrt{D_a+D_w}+6T(D_a+D_w)+3CT .
$$
Total loss is bounded by $C+1/(2T)$ from the energy identity. The second inequality in (2) follows from the first and this path bound.

### Exact horizontal waves

For the exact pair $\psi=H(Kx_h+\phi)/n$ satisfies $\Delta\psi=-n^2\psi$, so $U=J\nabla\psi$ transports its own vorticity without change. The horizontal convection is a pressure gradient since its curl and spatial mean vanish. Thus $a=A_0e^{-\nu n^2t}U$ is the unforced solution in the translating frame. For $r<1$, e.g. on $H=0$, $\cos\theta_1$ has fixed sign and magnitude at least $\sqrt{1-r^2}$ along each branch. The second angle winds for nonzero steady amplitude. For $r=1$ the familiar separatrices close the cells. Both cases have $P=1,\Xi=0,D_a\le1/(2T)$, proving (1) from (2) when $E=0$.

## Deformation on regular streamlines

Write $F=J\nabla H$ in the phase torus. This subsection also works for uniformly bounded $C^2$ profiles H with integer K of full rank and n the maximum row length. Along a streamline with $|F|\ge m>0$ the phase flow $\Phi_s$ obeys
$$
 \|D\Phi_s-I\|\le C |s|/m^2 \tag{3}
$$
for $m\le1$. To check this, let $X=F(\Phi_s)$ and $Z=D\Phi_s\,z$ for a unit vector z. Both vectors solve the same trace-free equation with matrix $DF(\Phi_s)$. Therefore $\Delta_0=\det(X,Z)$ is constant. Write $Z=cX+\Delta_0 JX/|X|^2$. Direct differentiation gives
$$
 c'=\Delta_0\,\frac{(b+c_0)(x^2-y^2)-4a_0xy}{(x^2+y^2)^2}
$$
where $X=(x,y)$ and the matrix rows are $(a_0,b),(c_0,-a_0)$. Thus $|c(0)|\le1/m$, $|c'|\lesssim m^{-2}$ and $|Z|\lesssim 1/m+|s|/m^2$. This proves (3) for $|s|\ge1$. For smaller times integrate the linear equation with the uniform bound on $DF$.

In the physical flow of $AU$, elapsed phase time is $s=(\det K/n)\int A$ by $KJK^\top=(\det K)J$. For its map $\mathcal X$ in either time direction,
$$
 D\mathcal X-I=K^{-1}(D\Phi_s-I)K,\qquad
 \|D\mathcal X-I\|\le C n m^{-2}\int |A|. \tag{4}
$$
The inverse matrix factor cancels the determinant in elapsed time since $\|K^{-1}\|\|K\|\le 2n^2/|\det K|$. Subtracting the identity **before** conjugating is important near parallel waves.

For $0<h<1$ take a smooth cutoff $\chi$ depending on H, zero within h of any of the four values $\pm1\pm r$, one outside their $2h$ neighbourhoods and between zero and one. A product of four fixed rescaled cutoffs gives $\|\nabla_h\chi\|_\infty\lesssim n/h$, including overlapping neighbourhoods. Because the phase map pushes uniform measure to uniform measure,
$$
 |\{\chi\ne1\}|\lesssim\sqrt h,\qquad
 |F|\ge h/2\ \text{on the support of }\chi . \tag{5}
$$
For the measure bound fix the second angle and use the square-root bound for the preimage of any interval of length $4h$ under sine, obtained by integrating the arcsine density. For speed put $x=\cos\theta_1,y=\cos\theta_2$. Choosing the signs closest to each sine shows $h\le x^2+r y^2$ on the support. If $r<h/2$ then $x^2\ge h/2$. Otherwise multiply by h and use $hr\le2r^2$. This proves $h^2\le4(x^2+r^2y^2)$ even as the secondary wave disappears. The support is invariant under the reference motion.


## Comparing fresh input on a block

For a comparison v starting at zero on a block, write $V=\nu\int\|\nabla v\|_2^2$ there. Suppose its transport equation without viscosity differs from the true vertical load by an error of integrated RMS at most a fixed constant. Set $z=w-v$. Then z starts with norm at most one, sees that error and the viscous source $\nu\Delta v$. Testing with z, integrating by parts and absorbing half the gradient cost gives
$$
 \sup\|z\|_2^2,\ \nu\int\|\nabla z\|_2^2
       \le 1+2C\sup\|z\|_2+V .
$$
Each left side separately has this bound. Hence $\nu\int\|\nabla w\|_2^2\lesssim 1+V$ on the block. The comparison can be chosen after observing the interval since it is a proof device. It is never applied as a force or measurement.

Assume $d$ sufficiently small since otherwise the energy bound suffices. Set $M=d^{-1/21}\ge1$ and $h=M^{-4}$. End a block at each profile change and whenever
$$
 \int\left((1+B)/M+\|e\|_2+M^{10}n\|a-AU\|_2\right)=1
$$
since the last boundary. The number of blocks is at most $P+C T/M+TE+TM^{10}\Xi$. Each has length $\ell\le M$ and $\int B\le M$. Denote $L=\int |A|$ on a block. Let $v_1$ solve $(\partial_t+AU\cdot\nabla_h)v_1=b$ from zero and let $v_0$ just integrate b at fixed positions. By characteristics,
$$
 \|v_1-v_0\|_\infty\lesssim ML,\quad \|\nabla v_0\|_\infty\le M,\quad
 |\nabla v_1|\lesssim M(1+n h^{-2}L)\ \text{on the support of }\chi .
$$
The last estimate uses (4) for all subintervals.

* If $L\ge1$, use $v=\chi v_1$. The missing load $(1-\chi)b$ costs at most $C h^{1/4}M$ in integrated RMS by (5). The cutoff derivative contributes $O(nM/h)$, absorbed by $O(nMh^{-2}L)$.
* If $L<1$, use $v=\chi v_1+(1-\chi)v_0$. Under reference transport the remaining error is $(1-\chi)AU\cdot\nabla_h v_0$. It costs $O(h^{1/4}ML)$ in integrated RMS. Now the cutoff derivative multiplies $v_1-v_0$, costing only $O(nML/h)$.

Both errors are bounded because $h^{1/4}M=1$. Both comparisons have
$$
 \|\nabla v\|_\infty\lesssim M(1+n h^{-2}L)\lesssim nM^{10}.
$$
Thus the additional error from the actual horizontal velocity is bounded by the stopping rule. There is no vertical derivative of v. The two choices avoid a spurious gradient cost proportional to n on blocks where the waves have already decayed.

On a block, Cauchy gives $\ell L^2\le M^2\int A^2$. Therefore, summing over the disjoint blocks and using the projection estimate,
$$
 T^{-1}\sum V\lesssim \nu M^2+M^4 h^{-4}\nu\overline{n^2 A^2}
 \lesssim \nu M^2+M^{20}D_a .
$$
Together this gives
$$
 D_w\lesssim P/T+1/M+E+M^{10}\Xi+\nu M^2+M^{20}D_a .
$$
Since $M^{21}d=1$ and $\nu=T^{-4}$, this proves (2). The bound on integrated loss applies also to a union of profile intervals, using the same denominator T and charging only those intervals. No launch on a boundary requires a uniform gradient estimate.

## A consequence for reading phases

Let $h$ denote a target vector of $k$ unit phases divided by $\sqrt k$. Suppose a single map of the instantaneous record, with fixed Lipschitz constant $L$, approximates $h$ with Euclidean error at most $\alpha<1/2$ at each observation. A probability measure $\mu$ on observations gives $G=k\int hh^*\,d\mu$ with $h$ written as a column. Exact cancellation of all distinct column pairs requires $G=I$. This is an orthogonality condition on the address functions. It does not imply statistical independence of all the phases. Define the squared response to wrong matches, summed and averaged over addresses, as $\mathcal E=\|G-I\|_F^2/k$.

For instance, take three families of unit phases $P_i,Q_j,Z_l$ with $s$ choices in each family and $k=s^3$. For the row entries $P_i Q_v Z_l/\sqrt k$, the product
$$
 (P_i\bar Q_j)(Q_v\bar Z_w)(Z_l\bar P_u)
   =(P_i Q_v Z_l)\overline{(P_u Q_j Z_w)}
$$
tests one entry of G upon averaging. To realize the matrix trace tensor this average must equal one exactly when $i=u,j=v,w=l$ and zero otherwise. The cyclic choice with exponents $i,sv,s^2 l$ on k equally weighted labels works because their sums exhaust the k residues exactly once. Pairwise tests alone can miss errors. If independent uniform digits x and y generate the third digit $z=x+y\bmod s$, every pair is uniform but the first harmonics satisfy $P_1 Q_1\bar Z_1=1$ identically.

Choose a fixed $\eta$ with $2L\eta+2\alpha\le1$. Cover the records by balls of radius $\eta$ around a maximal separated set, assigning each observation to a single ball. Target vectors in one ball are within distance one by the triangle inequality. Their inner product has real part at least $1/2$, so its squared modulus is at least $1/4$. The masses of the balls sum to one. The trace formula and Cauchy give
$$
 1+\mathcal E=k\iint|\langle h,h'\rangle|^2\,d\mu\,d\mu'\ge k/(4N_\eta).
$$
For $k\asymp ST$, (1) forces $1+\mathcal E\gtrsim R^{1/168}$. This is an aggregate obstruction for a common instantaneous reader. It does not bound every individual mismatch from below or cover a device that can use a separate clock or an independent memory.

## Reproduction and limits

[OpenChannelPacking.lean](../checks/OpenChannelPacking.lean) checks 28 supporting steps, including the angular cancellation, tangent equation, cutoff margin, comparison energy inequalities and exponent arithmetic. The PDE proof, the construction of the comparisons and their composition into (1) and (2) are written mathematics. The Lean file does not formalize the full theorem. All declarations are standalone and the file prints an axiom report for every theorem.

The environment uses Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` as pinned in the repository. From the repository root with the usual Mathlib cache available, run

```sh
(cd lean/mathlib && lake env lean ../../checks/OpenChannelPacking.lean)
python3 -B checks/verify_triangle_channels.py
```

The [Python script](../checks/verify_triangle_channels.py) uses NumPy and SciPy. The recorded run used Python 3.15.3, NumPy 2.6.0 and SciPy 1.18.1. The checks include all cyclic joint Gram entries through $s=8$ and every entry of the edge product tensor through $s=4$. The dependent digit control gives $\mathcal E=1,3,7$ at $s=2,4,8$.

* The regular-speed test covers 393,216 sampled points with amplitude ratios from zero through one. The phase and physical variational equations were integrated together at ratios .35, .9999 and 1. The row pairs were $(3,4),(-4,3)$, then $(1,12),(-1,12)$ and $(1,4096),(-1,4096)$. Relative errors scaled by $\max(1,\|D\mathcal X\|_F)$ in the conjugacy were below $3\cdot10^{-15}$. These tests check an identity. They are separate from the uniform inequalities.
* With $\nu=1/32768$ and $A=.55e^{-\nu n^2t}$ solve the vertical problem driven by $e^{ix_1}$ from zero through time .6 on the frequency sublattice $(1,0)+K^\top(i,j)$. This complex test combines two real probes. For the first two matrices above at all three ratios, radii 12 and 20 agreed in integrated loss to $10^{-14}$. The energy identity was checked separately. For the open case $r=.35$ the losses were about $2.50\cdot10^{-6}$ and $5.06\cdot10^{-6}$.
* For a conditional open-channel check take rows $(0,n),(n,0)$, $r=.35$, $A=.65 e^{-\nu n^2t}$ and $\nu=n^{-6}$. Follow 1,024 independent pairs of backward histories for one time unit from the origin. At 256 steps the RMS distances in the lift were as follows.

| n | Travel from the endpoint | Separation of paired histories |
| ---: | ---: | ---: |
| 4 | .62568 | .05183 |
| 8 | .62931 | .00597 |
| 16 | .63040 | .000797 |
| 32 | .62963 | .0000952 |

The 128-step runs also had travel above .58. The samples at the two resolutions use different random seeds. This illustrates the difference between travel and separation at one endpoint. It does not estimate a uniform dispersion rate.

## Context

[Bruè, Coti Zelati and Marconi](https://arxiv.org/abs/2211.14057) use invariant regions with linear flow-map growth to study enhanced dissipation for autonomous Hamiltonian flows. [Elgindi, Hu and Šverák](https://arxiv.org/abs/1511.02530) discuss the line and circle alternatives for finite-mode two-dimensional Euler solutions. Related small-noise motion near cellular boundaries is studied by [Hairer, Iyer, Koralov, Novikov and Pajor-Gyulai](https://arxiv.org/abs/1607.01859). Here we seek a finite-window count for arbitrary low-band vertical inputs, which requires estimates uniform through the channel transition and under changes in the angle. No priority claim is made.
