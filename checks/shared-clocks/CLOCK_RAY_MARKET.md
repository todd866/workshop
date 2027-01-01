# Can the same visible start send a shared rhythm to opposite loads?

[Collective correction](CLOCK_RAY_BRAID.md) · [Earlier wiring game](CLOCK_RAY_FORK.md) · [Lean steps](RayMarket.lean) · [Numerical checks](clock_ray_market.cpp) · [Index](README.md)

Ten rotors share five adjustable contacts. Each contact divides one unit of spring stiffness between two movable loads. Using the left load costs extra at every site. No rule tells a contact to join the majority or rewards synchronisation.

**The more costly load can gain every contact.** There are open sets of initial states leading to each load. For generic initial data all five contact angles eventually rotate together at a rate inherited from the initial motion. All ten rotor speeds can stay distinct in the limit. What gets selected is which load receives the contacts. The presence of a shared rotating output follows from the mechanical construction under either outcome.

In a numerical comparison the two preparations agree on the following quantities.

| At the start | Both preparations |
|---|---:|
| Fraction allocated left at each contact | 0.727 |
| Total mechanical energy | 1.75328578 |
| Magnitude of the mean phase vector | 0.676688787 |
| Both load positions and velocities | Identical |
| Every rotor and selector velocity | Identical |

Reverse the **ordering of the five angles across sites** while leaving the local costs in place. In one run the allocation to the costly load tends to zero. In the other it tends to one. The difference survives two step halvings. With all local costs made equal, both runs favour the same load. The initial acceleration difference follows algebraically. The different final outcomes for this particular comparison are numerical.

## What can change

Number the five sites cyclically from zero. At each put two primary angles $a_i,b_i$ and a selector angle $h_i$. The contact angle and unit tip are

$$p_i=a_i+b_i+a_{i+1},\qquad u_i=(\cos p_i,\sin p_i).$$

Two consecutive contacts share a rotor. The grouping of rotors into these overlapping triples is assumed. The competing loads have no assigned membership. Put $w_i=\sin^2 h_i$ and $m=\sum_i w_i/5$. The fractions going left and right are $w_i$ and $1-w_i$. The left contact has a local potential cost $c_i w_i$, with $c_i=(4+i)/100$. This is a stored energy cost, not a continuing fee per unit time.

Let $x,y$ be the two planar load positions, with zero inertia and instantaneous elastic force balance. The potential before eliminating them is

$$V=\frac15\sum_i\left[\frac{w_i}{2}|u_i-x|^2+
\frac{1-w_i}{2}|u_i-y|^2+c_i w_i\right]
+\frac14(|x|^2+|y|^2)+\frac18|x-y|^2.$$

All terms are rotation invariant. Write $l=\sum_i w_i u_i/5$, $r=\sum_i(1-w_i)u_i/5$. Then

$$M\binom{x}{y}=\binom{l}{r},\quad
 M=\begin{pmatrix}3/4+m&-1/4\\-1/4&7/4-m\end{pmatrix},\qquad
 D=\det M=5/4+m(1-m).$$

The matrix is positive definite. The reduced potential is
$V_*=\tfrac12+\sum_i c_i w_i/5-(l\cdot x+r\cdot y)/2$.
Its derivative with respect to a contact fraction, multiplied by five, is

$$c_i+\tfrac12\left(|u_i-x|^2-|u_i-y|^2\right).$$

Thus the force on the selector changes when other tips move the loads. Pinning both loads at the origin leaves only the positive costs in this derivative. This is the mechanical source of the participation advantage.

## Dynamics and the clock

Every rotor and selector has inertia $1/5$. Let $q=(a,b)$, $Pq=p$ and let $L$ be the five-cycle graph Laplacian. Use the [outgoing-line construction](CLOCK_RAY_CHOIR.md) on adjacent contact differences and on each selector. With no incoming waves the reduced equations are

$$\ddot q=-P^T(5\nabla_p V_*+0.1 L\dot p),\qquad
 \ddot h=-5\nabla_h V_*-0.4\dot h.$$

The physical energy loss rate is
$-[0.1\sum_i(\dot p_i-\dot p_{i+1})^2+0.4\sum_i\dot h_i^2]/5$.
The lines carry that energy away. Reversal would also reverse their wave histories. The local arrow relies on the boundary preparation. These equations use physical time.

Since $PP^T=3I+A$ for cycle adjacency $A$, its row sum is five. Rotation invariance and the zero row sums of $L$ imply that $\Omega=\sum_i\dot p_i/5$ is constant. The velocity in $\ker P$ is also constant. The damped variables are the four independent differences of the contact angles and the five selectors. Relative kinetic energy means the kinetic energy of these variables after removing the orthogonal projection of rotor velocity onto $\{v:Pv\text{ is constant across sites}\}$. It includes all selector kinetic energy.

When the contacts align, their common phase advances at $\Omega$, which can have either sign or vanish. Both load positions rotate with it. With $\Omega\ne0$ the successive returns to any chosen ray have asymptotic spacing $2\pi/|\Omega|$. A ray gives a phase convention. The equations supply no counter of completed turns. A zero-mean start gives no rotating clock in the limit.

On the attracting motions there are six free rates. Choose five rates $\dot a_i$ and one $\Omega$, then set $\dot b_i=\Omega-\dot a_i-\dot a_{i+1}$. These are exactly the preserved velocity subspace. Equality between any two primary rates requires an extra linear constraint, so generically the ten limiting rates are distinct. In particular an initially unbalanced set of contact speeds can converge to a common rate without collapsing all underlying motion.

## Why only two stable allocation outcomes survive

First fix the fractions and minimise over contact angles. After elimination the quadratic interaction between tips has coefficients proportional to

$$K_{ij}=(w_i,1-w_i)M^{-1}(w_j,1-w_j)^T.$$

Every entry is positive, including for opposite allocations. Therefore the minimum occurs at alignment. Here we also need to rule out other local minima.

At any stationary point without a negative curvature direction, each $u_i$ must be parallel with positive orientation to $H_i=w_i x+(1-w_i)y$. Indeed the angular derivative requires collinearity. The second derivative of the reduced potential in that angle is $u_i\cdot H_i/5-K_{ii}/25$. Thus zero field and opposite orientation both give negative curvature. Now $x$ is a strictly positive combination of all tips by the first row of $M^{-1}$. Substituting $u_i=H_i/|H_i|$ gives $x=A_0 x+B_0 y$ with $B_0>0$ if any right share exists. Hence both loads lie on a common line. If only left shares exist the same conclusion follows directly from force balance. All tips are therefore collinear. A split into opposite directions has negative curvature on rotating one class relative to the other, by strict positivity of the cross coefficients. The contact angles can be varied independently since $P$ has full row rank.

At alignment the load radii and mechanical part of the potential are

$$X=1-\frac{2-m}{2D},\qquad Y=1-\frac{1+m}{2D},\qquad F(m)=\frac12-\frac{3}{8D}.$$

The marginal elastic cost is

$$g(m)=F'(m)=\frac{3(1-2m)}{8D^2},\qquad
 g'(m)=-\frac{3[D+(1-2m)^2]}{4D^3}<0.$$

An interior selector at a critical point has $c_i+g(m)=0$. Its second derivative is strictly negative by $g'<0$ and $dw_i/dh_i\ne0$. With all selectors at endpoints, $m$ lies on the grid $k/5$. The inequalities checked in Lean give

* For $m\le3/5$, every $c_i+g(m)>0$. Any fully left selector is unstable.
* For $m\ge4/5$, every $c_i+g(m)<0$. Any fully right selector is unstable.

These cases cover the grid. The two unanimous endpoints have strictly positive curvature in all selector directions and all relative phase directions, with vanishing mixed derivatives there. Their potential energies are $1/5$ on the right and $13/50$ on the left. The second is a local minimum even though every site pays extra. A split with selectors set **exactly** at endpoints and with zero selector velocities stays split, regardless of phase motion, since the selector torques contain $\sin(2h_i)$.

## Convergence and the meaning of generic

Here is the analytic argument behind the generic claim. It uses the real analytic gradient inequality and the local centre-stable manifold theorem. Neither is formalised here.

Project out the freely rotating directions, and take flat mass-normalised coordinates for the remaining angles. The potential $U=V_*$ is analytic on a compact torus since $D>0$. The equation there is $\dot z=v,\ \dot v=-Cv-\nabla U$ with constant positive definite damping $C$. Indeed the projected cycle Laplacian is positive on the relative subspace and each selector has its own line. All motions have bounded forward velocity. The decreasing energy and compactness imply every limit orbit is stationary, since a constant energy requires $v=0$.

For detail, following the [deformed energy method for damped gradient systems](https://arxiv.org/abs/1411.8005), set $H=U+|v|^2/2+\epsilon\nabla U\cdot v$. Differentiation adds $\epsilon(v^T\nabla^2U v-\nabla U\cdot Cv-|\nabla U|^2)$ to $-v^TCv$. By bounded Hessian and Young's inequality, for small fixed positive $\epsilon$ this yields $-\dot H\ge c(|v|^2+|\nabla U|^2)$ for some $c>0$. Also $|\nabla H|\le C_1(|v|+|\nabla U|)$. The analytic gradient inequality near the compact limit set gives $(H-H_\infty)^{1-\theta}\le C_2|\nabla H|$ with common $\theta>0$ by a finite cover. Differentiating $(H-H_\infty)^\theta$ now bounds the integral of $|v|+|\nabla U|$. Both position and velocity converge.

A negative curvature direction of the Hessian $B$ of $U$ yields a positive real growth rate. The smallest eigenvalue of $\lambda^2I+\lambda C+B$ is negative at zero and positive for sufficiently large $\lambda$. At a zero, the linearised flow has an unstable mode. Apply the [local centre-stable theorem for a time-one map](https://proceedings.mlr.press/v97/panageas19a/panageas19a-supp.pdf#page=1). In a neighbourhood of each such stationary state, orbits staying there forever lie in a lower-dimensional disk. Cover these states by countably many such open neighbourhoods. Convergence to one of them implies eventual residence in one neighbourhood. The countable union of backward integer iterates of the disks has measure zero, since the flow maps are smooth diffeomorphisms. This argument allows a continuum of saddles. Generic here means outside a volume-null set of initial positions and velocities, not any sampling law supported on a symmetry or an endpoint.

## An energy barrier with an initially reluctant site

At $m=0.7$ the least possible local cost is 0.037. Fill the cheapest three shares and half the fourth to see equality. Thus every path crossing that allocation needs relative kinetic plus potential energy at least

$$F(0.7)+0.037=0.28015068\ldots.$$

Start aligned with shares $(0.999,0.999,0.999,0.999,0.004)$ and zero relative and selector velocities. The energy under consideration is $F(0.8)+0.04402=0.27806255\ldots$. This leaves a margin exceeding 0.002. Small changes including unequal phases and speeds are permitted within that margin. The system stays above 70% left allocation and for almost all such starts ends entirely left, including the highest-cost site that began 99.6% right. The complementary start is trapped on the right side by the same argument. This establishes two basins without choosing a time to read the result.

## Equal observations can precede different accelerations

Give each site left share $w=0.727$, zero selector velocity and common port velocity 1.7. Take port angles in radians

$$(0.07,\ 0.27,\ -0.14,\ 2.16,\ -0.39)$$

and compare the reversed ordering at the same sites. The means $l,r$, initial load velocities, spring energy and individual primary velocities agree. The mean angular speed in this comparison is a supplied initial condition. The load positions here are massless solutions, so their velocities follow by differentiation.

Let $\Delta$ denote original minus reversed. The cycle and the equal weights are reflection symmetric. At the initial instant the port angular accelerations are reflected too, because $PP^T$ and $L$ respect reflection. The selector accelerations of the weights satisfy

$$\ddot w_i=-4w(1-w)\left[c_i+\tfrac12(|u_i-x|^2-|u_i-y|^2)\right].$$

Consequently $\Delta\ddot m=0$ but the horizontal component of $\Delta\ddot l$ is

$$-\frac{4w(1-w)}5\sum_{i=0}^4 c_i\left(\cos p_i-\cos p_{4-i}\right)>0.$$

Both paired cosine differences for indices 0 and 1 are positive and both cost differences negative. The corresponding right sum changes by the opposite amount. Differentiating the load equations twice, $\Delta\ddot x$ has positive horizontal component and $\Delta\ddot y$ negative. This proves an immediate physical difference before considering the numerical destination.

## Reproduction and limits

[RayMarket.lean](RayMarket.lean) checks 20 algebra and order steps. These include the load equations at alignment, positivity bounds, derivative expression as a distance difference, signs at endpoint allocations, the energy barrier arithmetic and the reflected acceleration signs. The differential equations, differentiation, spectral and convergence arguments and the basin interpretation are written proofs.

Use Lean 4.36.0 with Mathlib and a C++17 compiler. Keep assertions enabled.

```sh
lake env lean -j1 -DwarningAsError=true RayMarket.lean
g++ -std=c++17 -O2 -Wall -Wextra -Werror clock_ray_market.cpp -o market
./market
```

[The experiment](clock_ray_market.cpp) integrates the ten primary angles and five selectors with outgoing waves eliminated. It checks the energy plus radiated energy, mean speed, endpoint controls and the reflected pair at steps 0.02, 0.01 and 0.005 through model time 220. In the reflected runs the smallest final gap between primary speeds was about 0.01. A separate scan of equal starting shares from 0.51 through 0.95 by 0.01 found 18 of 45 cases with opposite numerical winners for two chosen patterns. The 0.727 pair was found by a targeted search. These counts are not estimates for a random population.

The physical architecture has two possible loads, a finite stiffness constraint, elastic costs, adjacent wave channels and fixed overlapping triples. The actual allocations adjust through mechanical forces. An endpoint can be locally attracting even when a different endpoint has lower total energy. This is a model of differential occupation and a shared time reference. There is no demonstration that the triples evolve, that all internal diversity is advantageous, that clocks reproduce or that chronological order emerges without background time.
