# Can a population pass on a rhythm without passing on its individual frequencies?

[Lean algebra](RayCopy.lean) · [Reproduce](check_ray_copy.py) · [Earlier work on energy and recruitment](CLOCK_RAY_TITHE.md) · [Index](README.md)

Two populations touch briefly and separate. Each then plays its own sequence of phases. What survives is a set of relationships between oscillators.

In this constructed example, **64 oscillators can pass on 16 independent binary choices while retaining 48 continuous phase directions**. With uniformly distributed free phases on a settled population, the entire histories of any 15 oscillators have the same law for every choice. A particular set of 16 reveals one parity exactly. The receiver can go on to transmit the pattern again.

The population inherits **which attracting set it occupies**. We supply the same interaction law and wiring to both populations. We do not transfer a new law of motion. This distinction matters for theories of inheritance before molecular copying.

## A family of collective rhythms

Let $k=4^m$ with integer $m\ge1$. Index the rows and columns of $H$ by binary strings of length $2m$ and put $H_{ij}=(-1)^{i\cdot j}$ with the dot product taken modulo two. Distinct rows cancel in pairs by toggling a coordinate on which their indices differ. Thus $HH^T=kI$.

Write the $4k$ angles in radians as $\theta=(p,q,u,v)$, in four blocks of length $k$. The $k$ collective angles are

$$z=A\theta=(u-v)-H(p-q),\qquad A=(-H,\ H,\ I,\ -I).$$

They are defined modulo $2\pi$ since the coefficients are integers. Every row sums to zero. A common phase shift changes nothing, and no oscillator serves as an external phase reference. Each row contains $N=2(k+1)$ nonzero entries of magnitude one and $AA^T=NI$.

Give the oscillators natural rates $\omega$, coupling strength $\kappa>0$ and autonomous dynamics

$$\dot\theta=\omega-\frac{\kappa}{N}A^T\sin(2A\theta).$$

The sine acts componentwise. This is a deliberately chosen many-body restoring force. Equivalently it is gradient descent on $-\kappa\sum_j\cos(2z_j)/(2N)$ superposed on the free rotation. Multiplying by $A$ gives independent scalar equations

$$\dot z_j=\Delta_j-\kappa\sin(2z_j),\qquad \Delta=A\omega.$$

For $|\Delta_j|<\kappa$ each has two stable roots $\lambda_j+\pi b_j$, where $\lambda_j=\tfrac12\arcsin(\Delta_j/\kappa)$ and $b_j\in\{0,1\}$. The derivative there is $-2\kappa\cos(2\lambda_j)<0$. The intervening unstable roots separate the basins. Each choice of $b$ defines a connected attracting torus of dimension $3k$, since $p,q,v$ are free and $u$ follows uniquely. Attraction is transverse. Points on a torus need never approach one another. A uniform random starting point gives independent fair choices because conditional on $p,q,v$, uniform $u$ makes the collective angles independent and uniform, with two equally long basins each.

On every such torus the velocity is

$$w=(I-A^TA/N)\omega.$$

This is the projection onto $\ker A$. Different populations may have different $w$ and different $\lambda$. Any tangent rates can be realised by taking $\omega=w+A^T\Delta/N$. The free rates in $p,q,v$ may be rationally independent, in which case the orbit is dense on the torus by the usual irrational torus flow criterion. If all natural rates are identical, the same branches exist but settled motion is just a common rotation. The 48-dimensional set then contains only one-dimensional orbits. Distinct rates alone also need not be rationally independent.

## Why fifteen complete histories can miss the pattern

Fix the rates independently of the label and draw $p,q,v$ independently uniformly on their circles on a settled torus. Consider an integer Fourier character of the $4k$ angles. Substituting $u=v+H(p-q)+\lambda+\pi b$ and integrating each free angle makes its expectation zero unless its coefficient vector is

$$A^T h=(-H^T h,H^T h,h,-h),\qquad h\in\mathbb Z^k.$$

In that case the character equals $\exp(i h\cdot(\lambda+\pi b))$ identically. Write $s$ and $t$ for the numbers of nonzero coordinates of $h$ and $H^T h$. For $h\ne0$,

$$k\|h\|_2^2=\|H^T h\|_2^2\le t\|h\|_1^2\le ts\|h\|_2^2.$$

Hence $2(s+t)\ge4\sqrt{k}$. Every smaller set has all its nonconstant Fourier coefficients zero, which characterises uniform product measure on that subtorus of observed coordinates. Adding the same deterministic $w t$ for each label proves the path-law claim. This is an ensemble statement about settled histories. It excludes the pulse and relaxation transient. Extra knowledge of unobserved initial phases can change the inference.

The bound is sharp. Take $h$ to indicate an $m$-dimensional binary subspace. Its transform equals $\sqrt{k}$ on the orthogonal subspace and zero elsewhere by pair cancellation. Exactly $4\sqrt k$ oscillators suffice to recover the parity of the selected bits after subtracting the known offset $h\cdot\lambda$. At $k=16$ this uses 16 oscillators. Recovering all the bits is a different task.

## How contact transfers the relationships

At a brief encounter, corresponding oscillators pool two complex amplitudes. Each pair leaves with the common angle

$$\gamma_l=\arg(c e^{i\theta_l}+e^{i\phi_l}),\qquad c>1.$$

Here $\theta$ is the stronger population and $\phi$ is arbitrary. We assume a common contact event, matched ports, phase reset and amplitude restoration. No port reads $b$, computes $A$ during contact or inspects another port. Subsequent evolution uses each population's own rates. The reset discards the difference in the reduced description and supplies a direction of transfer through amplitude imbalance. No claim of a closed reversible copier or a free energy source follows.

The angular error on each port is at most $\arcsin(1/c)$. In the stronger port's frame the sum is $(c+x,y)$ where $x^2+y^2=1$. The real part is positive and

$$(c+x)^2+y^2-c^2y^2=(1+cx)^2\ge0.$$

Equality is attainable. A row of $A$ therefore shifts by at most $D=N\arcsin(1/c)$. Alternatively a vector of angular errors $\epsilon$ gives a bound $\sqrt N\|\epsilon\|_2$ by Cauchy–Schwarz. These bounds allow correlated errors.

**A relay with no accumulation of mistakes.** Set $k=16$, $c=32$ and require $|\Delta_j|\le0.1\kappa$ in each population. Suppose each stronger collective angle starts within $1/4$ radian of $\pi b_j$. Every settled source qualifies. Both post-contact populations land within

$$1/4+34\arcsin(1/32)<1.35$$

of the same centres. Indeed $\sin(1/31)>1/32$ by the cubic lower bound. For $1/4\le |z_j-\pi b_j|\le1.35$ the sine term points inward with magnitude at least $0.4$ before multiplying by $\kappa$. This follows by checking $\sin(0.5)$ and $\sin(2.7)$, both above $0.4$. Even the worst detuning leaves inward speed at least $0.3\kappa$. The inner interval is forward invariant, and within $4/\kappa$ each population re-enters it. Each converges to its own stable root on disconnection. Induction allows arbitrarily many transfers provided each new sender has recovered and has the stated amplitude advantage. An endless supply of such encounters and their energetic cost are outside this model.

**A sharp failure in the zero-detuning case.** From a settled source a uniform guarantee over all targets requires $N\arcsin(1/c)<\pi/2$. At equality the unstable boundary is attainable. Above it, choose the individual errors along one row of $A$ with equal magnitude just over $\pi/(2N)$. All intermediate errors occur by continuity. Row orthogonality leaves all other collective angles unchanged. At $c=20$ maximal aligned errors already give $1.700709$ radians, flipping exactly one bit. Thus higher order also carries a price. Guaranteed transfer under this pulse rule needs an amplitude ratio growing linearly with $k$.

## What the checks cover

Run from this folder with Python 3.10+ and the Workshop Mathlib environment (Lean 4.36.0).

~~~sh
python3 -B check_ray_copy.py
file="$PWD/RayCopy.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

The integer checks verify the Gram matrix, rotation invariance and all 65,535 nonzero binary masks at $k=16$. The minimum support found is 16. The written proof covers arbitrary integer characters. A seeded numerical relay retained the same 16 choices over 100 transfers. The largest collective errors immediately after contact and after recovery were 0.434951 and 0.049528 radians. The adversarial controls flip one bit at ratio 20 and none at 32.

The 14 Lean lemmas cover finite algebra, including the conditional support bound from orthogonality and signs, projection of the feedback, the pulse cone and bounds on perturbations. The scalar flow, Walsh construction, probability argument, Fourier characterisation and relay induction are written mathematics. The numerical test integrates the reduced equations and does not independently establish the full flow.

This example supplies the interactions, energy for the pulses, time parameter and the ability to match ports. It addresses transfer to a compatible population. It leaves open whether competition builds that compatibility, pays for repeated amplitude recovery or favours a larger number of independent rhythms.
