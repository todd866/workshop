# Can oscillators generate a shared beat from zero collective motion?

[Earlier linear network](CLOCK_RAY.md) · [Lean steps](RayChoir.lean) · [Reproduction](clock_ray_choir.py) · [Index](README.md)

Put two oscillators at rest position and kick them equally hard in opposite directions. Their mean position and mean velocity are both zero. A linear spring between them can transmit energy, but it leaves the mean exactly zero forever.

**A local nonlinear spring changes that conclusion.** In the network below, even a kick with no collective component puts energy into a persistent common oscillation. The sites stay put. There are no offspring, messages, fitness scores, timed switches or external periodic drives.

The qualification matters. The network already has an undamped collective mode. What the interaction creates is its excitation. Its frequency is supplied by the identical restoring forces. The proof concerns a rhythm in physical time. It does not produce time itself.

## What moves and where the energy goes

Take any fixed, finite, connected undirected simple graph on $n\ge2$ sites. Let $L$ be its combinatorial Laplacian, with smallest positive eigenvalue $\lambda$ and largest eigenvalue $\Lambda$. Use unit masses. A site at displacement $x_i$ feels the squared differences from its neighbours through a shift of its spring's rest position. Define

$$b_i(x)=\sum_{j\sim i}(x_i-x_j)^2,\qquad u_i=x_i+\kappa b_i(x),\qquad
V(x)=\tfrac12\sum_i u_i^2+\tfrac12 x^TLx.$$

The interaction is local. For instance the gradient at site $i$ is $u_i+\sum_{j\sim i}[1+2\kappa(u_i+u_j)]\,(x_i-x_j)$. Each edge also sends energy into a wave line in proportion to the square of its relative velocity. With no incoming waves the equations and energy balance are

$$\ddot x+L\dot x+\nabla V(x)=0,\qquad
\frac{d}{dt}\left(\tfrac12\|\dot x\|^2+V(x)\right)=-\sum_{\{i,j\}}(\dot x_i-\dot x_j)^2.$$

One reversible realisation connects the end of a unit-speed, unit-impedance semi-infinite string to each difference $x_i-x_j$. On $s\ge0$ its displacement is $f(t-s)+g(t+s)$. Its endpoint velocity and effort into the string are $a+b$ and $a-b$, where $a=f'(t), b=g'(t)$. Their product is $a^2-b^2$. With $b=0$ the reaction is exactly the damping above. Reversal sends $(a,b)$ to $(-b,-a)$ and requires the outgoing history to return. The string energies account for all missing mechanical energy. Initially quiet strings and a kick at the boundary give the usual finite-energy travelling wave, with a possible velocity jump at the wavefront.

The complete oscillator and string equations allow reversal. The outgoing condition selects one direction. A finite reflecting line can bring back the energy. A common oscillation does no work on these particular lines, so adding loads sensitive to absolute motion would change the result.

## A clock starting with no collective energy

Write $m=\sum_i x_i/n$ and $y=x-m\mathbf1$. Start with $x(0)=0$ and $\dot x(0)=\epsilon w$ for any real unit vector with $\sum_i w_i=0$. All energy initially lies in differences. Since shifting every site equally leaves $b$ fixed, summing the forces gives the exact equation

$$\ddot m+m=-\frac{2\kappa}{n}y^TLy.$$

Already $m^{(4)}(0^+)=-4\kappa\epsilon^2 w^TLw/n$. This initial generation also occurs if the radiation lines are removed. Persistence is a separate question. A transient force could generate a pulse and subsequently cancel it.

**Claim.** Fix $\kappa\ne0$ and the graph. For every sufficiently small positive $\epsilon$, uniformly over those kick directions, there is a complex $Z\ne0$ with

$$\dot x_i(t)+\mathrm i x_i(t)=Z e^{\mathrm i t}+o(1)\quad\text{at every site.}$$

Each site can therefore use its own upward crossings to mark the same cycles at late times. The common phase comes from the initial motion. The energy left in the common mode is $n|Z|^2/2$, of order $\epsilon^4$ for fixed graph and coupling, compared with initial energy $\epsilon^2/2$. For small kicks the fraction retained goes to zero. Detectability in noise and power for a continuing load are separate questions.

## Why the generated oscillation cannot cancel

Use real orthonormal Laplacian modes on the zero-mean subspace. Write $w_j$ for the kick components and $d_j>0$ for the eigenvalues there. Let $h_d$ start at zero with unit velocity and solve

$$h_d''+d h_d'+(1+d)h_d=0.$$

For the linearised transverse solution $y_0$, component $j$ is $\epsilon w_j h_{d_j}$. Orthogonality eliminates every cross term in $y_0^TLy_0$. Define

$$J=\int_0^\infty e^{-\mathrm it}y^TLy\,dt,\qquad
J_0=\epsilon^2\sum_j w_j^2 R(d_j),\qquad
R(d)=\frac{2d}{(d+\mathrm i)(3+4d+2\mathrm i d)}.$$

Indeed, with $C=\int e^{-\mathrm it}h_d^2$ and $D=\int e^{-\mathrm it}(h_d')^2$ over the same half-line, integration by parts gives
$2D=(1+2d+\mathrm i d)C$ and $(2d+\mathrm i)D+\mathrm i(1+d)C=1$. Thus $d C=R(d)$. The real part of the denominator of $R$ is $d(1+4d)>0$. **Every transverse mode contributes with the same sign to one quadrature**, even if the sites move in opposite directions. Put $\mu=\min_j\operatorname{Re}R(d_j)>0$. Then $\operatorname{Re}J_0\ge\mu\epsilon^2$.

Here is an explicit bound on the error made by linearising. Set

$$\delta=8|\kappa|\Lambda\epsilon(1+1/\lambda).$$

It suffices that

$$\delta<1,\qquad
\frac{\Lambda}{2\lambda}\frac{\delta(2-\delta)}{(1-\delta)^2}<\mu.$$

1. Energy gives $\|u\|,\|\dot x\|\le\epsilon$. Also $\|b\|\le\sum b_i=2y^TLy\le2\Lambda\|y\|^2$. A first crossing of $\|x\|=2\epsilon$ is impossible since $\|x\|\le\epsilon+8|\kappa|\Lambda\epsilon^2<2\epsilon$ there. This bounds the solution globally.
2. The transverse equation has linear part $\ddot y+L\dot y+(I+L)y$ and forcing $f=-\kappa P[b+(Db)^Tu]$, where $P$ removes the mean. Summing absolute values over oriented edges and using Cauchy–Schwarz gives $\|Db\,v\|\le4\Lambda\|y\|\|v\|$. Thus $\|f\|\le8|\kappa|\Lambda\epsilon\|y\|$.
3. On any interval $[0,T]$ truncate this forcing to zero afterwards. For the linear response $z$ with zero initial data, all modes decay after $T$. In time $L^2$ on the full half-line, testing against $\dot z$ gives $\|\dot z\|_2\le\|f\|_2/\lambda$. Testing against $z$ gives $\|z\|_2^2\le\|\dot z\|_2^2+\|z\|_2\|f\|_2$. Hence $\|z\|_2\le(1+1/\lambda)\|f\|_2$. On the original interval $z=y-y_0$, so its norm there is at most $\delta$ times that of $y$.
4. The linear energy identity and the test against $y_0$ give $\|y_0\|_2\le E=\epsilon/\sqrt{2\lambda}$. Taking $T$ arbitrarily large yields $\|y\|_2\le E/(1-\delta)$ and $\|y-y_0\|_2\le\delta E/(1-\delta)$. Consequently
   $$|J-J_0|\le\Lambda\|y-y_0\|_2(\|y\|_2+\|y_0\|_2)\le\Lambda E^2\frac{\delta(2-\delta)}{(1-\delta)^2}.$$
5. Both $y$ and $\dot y$ are square integrable, the latter by dissipation. Bounded velocities and accelerations give uniform continuity, hence both tend to zero. The integrated mean equation gives $Z=-2\kappa J/n$. The stated bound makes $\operatorname{Re}J>0$. Convergence of both position and velocity implies a unique upward crossing near every sufficiently late upward zero of the limiting sine, with timing error tending to zero.

For two sites, $\lambda=\Lambda=2$, $\mu=72/685$. At $\kappa=1$ and $\epsilon=1/500$ the bound gives $|Z|>0.053\epsilon^2$. The inequalities are strict. Continuity also gives nearby initial states with persistent motion, although the statement about exactly zero initial collective energy concerns the specified preparations.

## What the model selects

The coupling channels energy from relative motion into collective motion. The environment drains the former and leaves the latter alone. This is selection by differential persistence in a fixed network. It assumes the graph, a specific nonlinear interaction, a common restoring frequency, and initially quiet radiation channels. No site needs to measure the mean. No site reproduces.

* With $\kappa=0$, the same kick has $m(t)=0$ for all time. The [earlier linear example](CLOCK_RAY.md) also requires an initial projection onto its surviving mode.
* If the individual quadratic restoring coefficients at the origin differ, the linearisation has stiffness $\operatorname{diag}(a_i)+L$ with $a_i>0$. Energy loss excludes growing eigenmodes. A nonzero imaginary-axis mode must have identical velocities at all sites, impossible for unequal $a_i$. Positive stiffness excludes a zero mode. The linearisation is then exponentially stable and sufficiently small motions decay also in the smooth nonlinear system. Oscillation by itself gives no guarantee of a common clock.
* The kick is simultaneous in this preparation, and the model uses continuous time. The mechanism does not derive an arrow of time, choose among all possible frequencies or implement multilevel reproduction. The smallness estimate depends on the graph. No infinite-network limit is asserted.

For related work on how dissipation shapes synchronisation, see [Manzano et al.](https://arxiv.org/abs/1302.3810). The calculation here concerns a classical nonlinear network and a uniform lower bound from zero collective excitation. No priority claim is intended.

## Checks and limits of verification

[Lean](RayChoir.lean) checks 18 algebraic steps including the port signs, edge work, transverse forcing estimate from scalar bounds, gain inequality, modal elimination and positivity, finite weighted sum, error algebra and two-site certificate. The ODEs, wave lines, integration, stability and convergence arguments above are written proofs.

[Python](clock_ray_choir.py) checks 1,000 rational modal identities. It also integrates paths with 2, 3, 5 and 7 sites directly in site coordinates using two step sizes, a smaller kick, reversed coupling and a linear control. It checks the energy ledger and transverse decay. For the seven-site example the predicted leading $J/\epsilon^2$ is $0.07861836-0.07979242\mathrm i$. The simulation at $\epsilon=0.002$ gives $0.07862598-0.07981662\mathrm i$. These finite checks illustrate the asymptotics, including cases outside the sufficient smallness bound.

Run with Python 3.10 or later and Lean 4.36.0 from a Mathlib checkout.

~~~sh
python3 -B clock_ray_choir.py
lake env lean -j1 -DwarningAsError=true /path/to/RayChoir.lean
~~~
