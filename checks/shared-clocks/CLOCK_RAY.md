# Can an exchange of energy carry a message and sustain a shared rhythm?

[Lean calculations](RayClock.lean) · [Reproduction code](clock_ray.py) · [Shared clocks](README.md) · [Earlier equilibrium example](CLOCK_ASSEMBLY.md)

Two unequal oscillators share a spring. Each can lose energy down a long chain and each has a small load that collects energy locally. No one tells the loads when to sample. In the model, changing only the **direction** of the sender's initial motion can change the receiver's final collection by a factor of **25**. The two sender preparations cost the same energy.

The effect reverses an intuitive reading of the first exchange. The motion that initially feeds the receiver through the spring ultimately leaves it with less usable energy. The one initially drawing from it leaves it with more. What matters is how much of the joint motion stays nearby long enough to feed the load.

| Initial sender velocity | Initial change of spring power into receiver | Receiver energy at load strength 0.001 | Weak-load limit |
|---|---:|---:|---:|
| +2 | +0.15 | 0.00976 | 0.00781 |
| 0, same spring | −0.15 | 0.07249 | 0.07029 |
| −2 | −0.45 | 0.19816 | 0.19525 |

Take receiver velocity +1, all displacements zero and one spring. Initial power itself is zero. The second column is its derivative. The finite-load column is numerical. The last column follows from the limit below.

**A resource threshold reads the signal.** A store starting empty that releases a latch at 0.10 units fires only in the last row for sufficiently small positive loads. The collection is monotone. The latch needs no timing reference and can tolerate an error of 0.02 in accumulated energy. Remove the receiver's initial motion and the two sender directions give identical local energy histories. Remove the spring and the sender has no influence at all.

This is an example of a physically usable cue. Encoding a deliberate message would require control of the sender's phase relative to the receiver. The latch and its cost are separate from the mechanical result. No claim about the historical origin of communication follows from this example.

## Two oscillators and their surroundings

At each distance $j=0,1,\dots$ write $q_j$ for the two displacements. The two mouths of the chains are at $j=0$. All masses are one. The load strength is $\epsilon\ge0$. Let

$$
C=\begin{pmatrix}1/2+g&-g\\-g&9/10+g\end{pmatrix},\qquad
\ddot q_0=-(3I+C)q_0+q_1-\epsilon\dot q_0,\qquad
\ddot q_j=-3q_j+q_{j-1}+q_{j+1}\quad(j\ge1).
$$

The chain springs have strength one. Ground springs have strength one in the interior and strengths $2+1/2,2+9/10$ at the mouths. A bridge of strength $g$ acts only between the mouths. The unequal grounding gives different uncoupled frequencies. We assume square-summable data. For the load calculation only the two mouths are initially excited.

The stiffness operator $K$ is bounded, symmetric and at least the identity. The mechanical energy $\mathcal E=(\|\dot q\|^2+\langle q,Kq\rangle)/2$ obeys

$$\dot{\mathcal E}=-\epsilon\|\dot q_0\|^2,\qquad
W_i=\int_0^\infty\epsilon\dot q_{0,i}^2\,dt.$$

Thus the two stores divide a finite resource with the chains. We assume ideal collection of this outgoing energy. Converting heat into work is not implicit in this definition. At $\epsilon=0$ the dynamics are reversible and conserve energy globally. At positive load the collecting law adds an explicit asymmetry. The preparation also supplies quiet surroundings. Incoming waves could return energy to the mouths.

## When do both ends keep the same beat?

Diagonalise $C$. Each channel has one boundary shift

$$\lambda_\pm=7/10+g\pm\sqrt{1/25+g^2}.$$

The interior supports extended waves with squared frequencies in $[1,5]$. A decaying eigenvector proportional to $r^j$ must satisfy $3-r-r^{-1}=3+\lambda-r$, hence $r=-1/\lambda$. The shifts are positive, so this gives a localised mode exactly for $\lambda>1$. Its squared frequency and fraction of squared norm at the mouth are

$$\omega_*^2=3+\lambda+1/\lambda,\qquad b=1-\lambda^{-2}.$$

The smaller shift stays below one. The larger crosses one at **$g=1/12$** because $\det(C-I)=1/20-3g/5$. At equality the alternating profile does not have finite norm. Neither individual mouth supports such a mode alone.

For $g>1/12$ let $e$ be a unit eigenvector for $\lambda_+$. Its components have opposite signs. With $\epsilon=0$, mouth displacement and velocity approach those of

$$
b\,e\left(Q\cos(\omega_*t)+(V/\omega_*)\sin(\omega_*t)\right),
\quad Q=e^\top q_0(0),\quad V=e^\top\dot q_0(0)
$$

for the stated mouth preparations. The dispersing part tends locally to zero. One way to see this is to eliminate the unexcited tails. In one channel put $z=3+s^2$ and solve $m+1/m=z$ with $|m|<1$ for $\Re s>0$. The mouth resolvent is $1/H(s)$ with $H=z+\lambda-m$. On the band $z=2\cos k$ approached at $s=i\omega+0^+$, $m=e^{-ik}$. Stieltjes inversion gives continuum weight

$$\frac{2\sin^2 k}{\pi(1+2\lambda\cos k+\lambda^2)}\,dk,\quad 0<k<\pi.$$

The density is integrable, including at the threshold. Outside the band the only possible pole is the one above, with weight $b$ by normalisation. The boundary values are regular in the open band and neither edge supports an atom, so there is no other spectral part. Changing variables to frequency and applying the Riemann–Lebesgue lemma proves the local decay for displacement and its derivative.

When $(Q,V)\ne(0,0)$, both mouths therefore have one zero crossing near each sufficiently late zero of the common sinusoid. On a small fixed interval around each zero, the derivative keeps a strict sign and the values at the ends have opposite signs. Outside the intervals the sinusoid stays away from zero. Shrinking the intervals shows that the mismatch tends to zero and the spacing tends to $\pi/\omega_*$. Each side can count locally. This gives neither a common epoch nor a unique arrow of time. The exceptional preparation $Q=V=0$ excites no persistent beat. The bound component was present in the initial projection. Linear evolution does not transfer energy into it from the other modes.

The unloaded shared beat and the loaded payoff use different limits. For any fixed finite run of late crossings the loaded motion approaches the unloaded one in displacement and velocity as $\epsilon\downarrow0$ by continuous dependence. One can obtain arbitrarily many accurate crossings with a sufficiently weak load. No positive load is claimed to power a permanent clock from finite energy.

## What a continuously attached load collects

Take the total collection at each positive $\epsilon$ first, then let $\epsilon$ tend to zero. Reversing the limits would give zero. In an eigenchannel with initial displacement $Q$ and velocity $V$, the transform of mouth velocity is

$$
U(s)=\frac{sV+(s^2-H(s))Q}{H(s)+\epsilon s}.
$$

Indeed the tail transform is $m^j$ times the mouth transform, which has numerator $sQ+V+\epsilon Q$. The energy identity makes velocity square integrable. Plancherel on the half-line, or first using a positive exponential cutoff then taking its limit, gives total channel collection $\epsilon\int_0^\infty |U(i\omega+0^+)|^2d\omega/\pi$.

For $\lambda\ne1$ the integral away from a fixed neighbourhood of any bound frequency contributes $O(\epsilon)$. The denominator is bounded away from zero on compact sets there, and velocity transform is $O(1/\omega)$ at infinity uniformly for small loads. Near a bound frequency $H(i\omega)$ is real. Differentiating the tail equation gives slope $-2\omega_*/b$ there. Substitute $\omega=\omega_*+\epsilon y$. The scaled integrand is bounded by a constant times $(1+y^2)^{-1}$ because the root is simple. The limiting integral is

$$
\frac{\omega_*^2 V^2+\omega_*^4 Q^2}{\pi}
\int_{\mathbb R}\frac{dy}{(2\omega_*y/b)^2+\omega_*^2}
=\frac b2(V^2+\omega_*^2 Q^2).
$$

This recovers the initial bound-mode energy in the limit. With no bound mode the limit is zero. The other eigenchannel has vanishing collection, so its interference in either local load vanishes by Cauchy–Schwarz. Load $i$ receives $e_i^2$ of the limiting total. The payoff calculation does not require detecting a crossing or identifying the frequency.

## A local resource as a signal

With $g=3/20$ the upper shift is $11/10$, $b=21/121$ and $e=(-1,3)/\sqrt{10}$. For velocities $(a,v)$ with zero displacements the right load receives in the limit

$$W_R(a,v)=\frac{21}{121}\frac{9}{20}\frac{(3v-a)^2}{10}.$$

At $v=1$ the three rows above are respectively $189,1701,4725$ divided by $24200$. At $v=0$ the sign disappears. Indeed the complete linear motion then changes by an overall sign, so the energy history agrees even at finite load. The cross term is the information carried by the relationship.

The spring power into the right mouth is $g(q_{0,L}-q_{0,R})\dot q_{0,R}$. Its derivative at the specified start is $g(a-1)$. Both endpoint powers plus the derivative of stored spring energy sum to zero. A reduction in a local store does not establish that the sender acquired the difference. The chains can carry it away.

## Does paying for a spring spread?

Consider a separate population experiment with the same mechanics. Each founder may supply a spring of strength $3/20$ in parallel, at a cost $c=0.06$ subtracted from a unit endowment. The two loads pool and split their output equally. This is an explicit sharing rule. The local signal calculation above needs no pooling.

Give each pair one unit of mechanical energy. Choose $((3I+C)^{1/2}q_0(0),\dot q_0(0))$ uniformly on the radius-$\sqrt2$ sphere in four dimensions, with all other sites at rest. This distribution fixes initial energy for each spring choice. It makes no choice of a target phase. The mean squares in the upper channel are $1/[2(3+\lambda)]$ and $1/2$ for displacement and velocity respectively. Total collection is bounded by one, so the limit also holds in expectation. The expected return per founder is zero without a bound mode and otherwise

$$R(\lambda)=\frac{1-\lambda^{-2}}8\left(2+\frac1{\lambda(3+\lambda)}\right).$$

| Contributors | Upper shift | Return per founder before cost | Net change for each contributor |
|---|---:|---:|---:|
| 0 | 0.9 | 0 | — |
| 1 | 1.1 | 0.04820 | −0.01180 |
| 2 | $1+\sqrt{0.13}$ | 0.12463 | +0.06463 |

Let $a$ and $d$ denote the one- and two-contributor returns. Let $p$ be the contributor frequency. With probability $r$ a partner has the same trait and otherwise is sampled at random. The pair shares with one and two contributors are $m=2p(1-p)(1-r)$ and $h=p^2+rp(1-p)$. Assign expected reproduction proportional to endowment plus expected return less own cost, with faithful inheritance. The contributor advantage is

$$G=(1-r)[a+p(d-2a)]+rd-c.$$

At $p=0.1$ it is **−0.00898 under random pairing** and **+0.02783 at half assortment**. These strict signs persist for sufficiently weak positive loads. At half assortment the limiting advantage exceeds 0.024 throughout $0\le p\le1$. Under proportional reproduction the frequency therefore rises to one from any positive starting share in the deterministic model. With no initial contributors it remains zero. Assortment, pairing and reproduction are supplied.

The split into between-pair and within-pair selection is exact. Multiply the change in frequency by mean reproductive weight. The result is

$$
p(1-p)G
=\underbrace{m(1/2-p)(a-c/2)+h(1-p)(d-c)}_{\text{between pairs}}
\;-\underbrace{mc/4}_{\text{loss within mixed pairs}}.
$$

In a mixed pair the contributor always earns less. The more productive pairs can still change the population. No part of the score rewards phase agreement. There is also no claim that shared timing is the only possible route to high returns. Here localisation gives both the return and the rhythm.

## Evidence and limits

[Localised modes in harmonic chains](https://arxiv.org/abs/1805.02923) and [synchronisation in oscillator networks](https://arxiv.org/abs/1302.3810) have prior literature. The calculations here concern this choice of two ends, loads, input ensemble and population rule. A finite reflecting chain can return energy. The asymptotic calculation requires infinite chains, or separate control of reflections on the time interval of interest.

Run the following from this directory. The Python code needs only the standard library. Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
python3 -B clock_ray.py
here=$PWD
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$here/RayClock.lean")
```

The [29 Lean declarations](RayClock.lean) check the spring threshold, eigenvector and tail relations, infinite geometric normalisation, scalar flux and transform identities, payoff bounds, the selection decomposition, and the local energy and latch inequalities conditional on the formula. The spectral argument, convergence of crossings, load integral and weak-load limit are written mathematics.

The [script](clock_ray.py) checks 20,402 rational selection cases, compares frequency integrals at two resolutions and integrates finite chains directly at zero load. For a single spring with initial mouth displacements $(0.7,-0.3)$ and velocities $(-0.6,0.9)$, 34 left zero crossings between 150 and 198 had right partners within 0.028 time units. With two springs the largest mismatch was below 0.0064. These are floating-point checks, with chain lengths 220 and 280 per side. They do not certify the asymptotic claims.

The equations use an ordinary time parameter. Reversible motion supplies a recurrent local event without an external pulse train. Quiet chains, energy collection and population replacement supply the asymmetry. The model leaves open how those conditions, the cost of making a record, and the order of reproduction could themselves arise.
