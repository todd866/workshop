# Can a shared rotation start from rest with zero total momentum?

[Competing loads](CLOCK_RAY_MARKET.md) · [Outgoing lines](CLOCK_RAY_CHOIR.md) · [Lean calculations](RayStart.lean) · [Experiment](clock_ray_start.cpp) · [Index](README.md)

The earlier five-contact model had a limitation. If its mean contact speed was zero, alignment left a stationary pattern. Here all ten primary rotors, all five selectors and a new free reaction rotor start at rest. The springs start displaced. No periodic input follows.

**In this model the contacts start turning together.** The reaction rotor turns the other way. The total momentum associated with rotating all contacts and the reaction rotor together stays zero. A contact passing the reaction rotor provides a recurring internal event without a fixed external direction.

The same small initial pattern of angles produces opposite rotations depending on which of two allocations the selectors start near. There is no change of the equations between the two runs.

| Allocation approached | Limit of common angular speed divided by $\varepsilon^3$ | Numerical ratio at $\varepsilon=0.00625$ |
|---|---:|---:|
| Right | between 0.21693 and 0.21694 | 0.216799 |
| Left | between −0.06334 and −0.06333 | −0.063221 |

Here $\varepsilon$ sets the size of both initial displacements. The result is local to the two stable allocations. It does not say that the system discovers either allocation starting from a neutral split. It assumes a reaction rotor, a particular passive linkage, outgoing waves and physical time. It establishes a mechanism for a shared rhythm under those conditions. It gives neither an origin of physical time nor a perpetual power supply.

## The additional mechanical connection

Keep [RayMarket](CLOCK_RAY_MARKET.md) with indices $i=0,\ldots,4$ modulo five, primary angles $a_i,b_i$, port angles $p_i=a_i+b_i+a_{i+1}$ and selectors $h_i$. The fraction to the left is $w_i=\sin^2h_i$ and the extra potential cost there is $c_i=(4+i)/100$ per unit share before averaging. Keep the two force-balanced planar loads, the relative port damping and the selector damping of that model.

Add a free angle $r$ of inertia $1/5$, the same as every other rotor. Attach one extra scalar wave line at each site with impedance $1/5$ and boundary displacement

$$z_i=f_i\sin\theta_i,\qquad f_i=\sin(2h_i),\qquad \theta_i=p_i-r.$$

The line can take energy only as this displacement changes. The factor $f_i$ vanishes at both unanimous allocations. Its square is $4w_i(1-w_i)$. The link is permanent. Its dependence on selector position is designed. Each line initially has constant displacement equal to its own boundary value, with zero velocity and no incoming wave.

The reaction on any coordinate $q$ is $-\dot z_i\,\partial_q z_i/5$, so the power delivered to the line is $\dot z_i^2/5$. With the outgoing waves retained, the line and rotor motion is reversible. Reversing the late motion requires the corresponding incoming waves. In the reduced equations the added port force multiplied by five is

$$T_i=-f_i\cos\theta_i\,\dot z_i.$$

The added selector acceleration is $-2\cos(2h_i)\sin\theta_i\,\dot z_i$. The reaction rotor acceleration is $-\sum T_i$. Since $PP^T$ for $p=Pq$ has row sums five, the mean port angle $\phi=\sum p_i/5$ on a continuous lift satisfies $\ddot\phi=\sum T_i$. Thus $\dot r=-\dot\phi$ from rest. The rotation symmetry shifts $a_i,b_i,r$ in proportions $2/5,1/5,1$. Its conjugate momentum is $(\dot\phi+\dot r)/5$. This is a generalised momentum of the gearing. No claim about the vector angular momentum of a laboratory mounting is needed.

## A preparation with no net initial phase bias

Put $\mu=(\sqrt5-1)/2$ and $u=(0,1,\mu,-\mu,-1)$. Take

$$r(0)=0,\quad a_i(0)=0,\quad b_i(0)=\varepsilon u_i,\quad
 h_i(0)=h_*+\varepsilon,\qquad h_*=0\ \text{or}\ \pi/2.$$

All velocities vanish. The reflected pairs give zero mean port angle and zero mean transverse tip displacement. The ordering relative to the unequal costs still matters. Replacing $u$ by $-u$ reverses the output by reflection. With equal costs, reversal of the site order about site zero is also a symmetry of the port equations. The combined reflection then forces zero mean rotation for this preparation. Disconnecting the extra lines restores the old conservation of mean port speed.

The useful exact identity is

$$T_i=-\tfrac12\frac{d}{dt}(f_i^2\sin\theta_i\cos\theta_i)
        -\tfrac12 f_i^2\dot\theta_i.$$

The summed boundary term vanishes initially by the paired pattern and finally because the selectors settle. The final mean speed is therefore

$$\Omega=-\tfrac12\sum_i\int_0^\infty f_i^2\dot\theta_i\,dt.$$

Sites moving in opposite directions need not remain equally coupled for equal lengths of time. The integral weights their motion by the intervening selector positions. The travelling waves carry away mechanical energy. The final rotations together retain energy $\Omega^2/5$ from the initial rest preparation. For small $\varepsilon$ that is of order $\varepsilon^6$ out of an initial excess of order $\varepsilon^2$.

## Why the infinite-time expansion is valid

Use relative port positions and speeds (subtract their means), selector offsets from $h_*$ and their speeds as the transverse vector $Y$. Write $v=\dot\phi$ and $\xi=\phi-r$. In these variables $\dot\xi=2v$. The remaining kernel motion of the primary rotors is decoupled.

At $Y=0,v=0$ the transverse linearisation is stable for every $\xi$. The old port dynamics have strictly positive relative stiffness and damping. The selector stiffnesses are $k_i=2(0.24+c_i)$ near the right endpoint and $k_i=2(0.24-c_i)$ near the left. They are positive. The extra lines add selector damping $4\sin^2\xi$ and no other transverse linear term. In particular the linear matrices $A(\xi)$ form a smooth periodic family of Hurwitz matrices. Uniformly in $\xi$,

$$\dot Y=A(\xi)Y+O(|Y|^2+|v||Y|),\qquad \dot v=O(|Y|^2)$$

for bounded small $v$. The second estimate uses $f_i=O(|Y|)$ and $\dot z_i=O(|Y|)$.

To see uniform decay without assuming that $\xi$ stays small, solve $A^T Q+QA=-I$ at each $\xi$. The integral of $e^{A^T t}e^{At}$ gives the positive solution. The Lyapunov operator is invertible, so $Q$ varies smoothly. Compactness gives uniform bounds on $Q,Q^{-1},Q'$. Differentiating $Y^T Q(\xi)Y$ gives $-|Y|^2+O((|Y|+|v|)|Y|^2)$. While both variables are small there is exponential decay. Integrating the bound on $\dot v$ keeps $v=O(\varepsilon^2)$, closing the small-data argument. Thus $|Y|\le C|\varepsilon|e^{-\lambda t}$ and the speed has a limit. These estimates also give continuity of that limit for nearby initial data at zero total momentum.

At each fixed time, differentiate the smooth equations at $\varepsilon=0$. The cycle adjacency has eigenvector $u$ of eigenvalue $\mu$. The relative port stiffness there is $K=(3/5)(3+\mu)$ since the occupied load has radius $3/5$. The damping is $(3+\mu)(2-\mu)/10=1/2$. The extra linear damping vanishes at the initial reference $\xi=0$. Thus

$$p_i/\varepsilon\to u_i A(t),\quad (h_i-h_*)/\varepsilon\to H_i(t),$$
$$A''+\tfrac12 A'+K A=0,\qquad H_i''+\tfrac25 H_i'+k_i H_i=0,$$

with both scalar motions initially one and at rest. The corresponding velocity limits hold too. In the impulse integral $f_i^2/\varepsilon^2$ is bounded by a constant times $e^{-2\lambda t}$ and $\dot\theta_i/\varepsilon$ stays uniformly bounded. Dominated convergence gives

$$\lim_{\varepsilon\to0}\Omega/\varepsilon^3=-2\sum_i u_i I(k_i),
\qquad I(k_i)=\int_0^\infty H_i(t)^2 A'(t)\,dt.$$

## Exact signs and returns

Set $c=1/2,d=2/5$. For $H''+dH'+kH=0$ with the stated initial data the Laplace transform of its square is

$$L(z)=\frac{z^2+3dz+2d^2+2k}{(z+d)(z^2+2dz+4k)}.$$

This follows by differentiating $H^2$ three times. The denominator gives its annihilating polynomial and the first three data are $1,0,-2k$. With $\omega=\sqrt{K-c^2/4}$, $A'=-K e^{-ct/2}\sin(\omega t)/\omega$. Therefore $I=-K\,\operatorname{Im}L(c/2-i\omega)/\omega$. At that point $z^2=cz-K$. Reduce numerator and denominator to $n_0+n_1z$ and $d_0+d_1z$, where

$$n_0=2d^2+2k-K,\quad n_1=c+3d,\quad
 d_0=d(4k-K)-K(c+2d),\quad d_1=(c+d)(c+2d)+4k-K.$$

It follows that

$$I(k)=\frac{K(n_1d_0-n_0d_1)}{d_0^2+c d_0d_1+K d_1^2}.$$

The entry at site zero has weight zero. Lean reduces the eight remaining exact values using $\mu^2+\mu=1$ and checks both strict intervals in the opening table. In particular the limiting speed is nonzero for every sufficiently small positive displacement and changes sign between allocations. The size of the rigorous small-data interval is unspecified.

Every relative angle $p_i-r$ eventually has derivative tending to $2\Omega$. Its consecutive full-turn crossings are eventually monotone with spacing tending to $\pi/|\Omega|$. The next return is defined by an internal relation. The model itself contains no device counting the returns.

There is a distinction between starting absolutely at rest and allowing invisible internal motion. In the first case the ten primary rates approach two values, $2\Omega/5$ and $\Omega/5$. One can instead add arbitrary initial velocities in $\ker P$, with $\dot b_i=-\dot a_i-\dot a_{i+1}$. They do not affect any contact, selector or reaction-rotor trajectory. A generic such preparation has ten distinct late primary rates and still starts with every port at rest. The model does not require all the internal rotors to move identically.

## Verification

[RayStart.lean](RayStart.lean) checks 22 algebraic steps, including the impulse identity, the square equation, exact rational reductions and the signs of the two cubic coefficients. The mechanical reduction, decay argument, limiting integral, transform and return-time conclusions are written mathematics. The numerical checks do not set a rigorous range for the asymptotics.

Use a Lean 4.36.0 Mathlib project and C++17 with assertions enabled.

```sh
lake env lean -j1 -DwarningAsError=true RayStart.lean
g++ -std=c++17 -O2 -Wall -Wextra -Werror clock_ray_start.cpp -o start
./start
```

[The experiment](clock_ray_start.cpp) integrates the full finite rotor equations after eliminating the two loads and outgoing wave lines. It checks momentum, the impulse integral, energy including radiation, five displacements on each branch, reflection, invisible motion, equal costs and disconnected additional lines. Near the right allocation at $\varepsilon=0.1$ the rate is about 0.0001854. Two longer runs at time steps 0.05 and 0.025 each detect three consecutive crossings of contact zero relative to the reaction rotor. The periods inferred from the late rates are 16944.970 and 16944.979 model time units respectively. In each run the measured intervals agree with the corresponding prediction to relative error below $10^{-6}$. Those periods are not in seconds.
