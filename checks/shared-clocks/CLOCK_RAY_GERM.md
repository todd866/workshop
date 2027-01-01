# Can one pulse pass on both a rhythm and the rules for spending energy?

[Receiver contest](CLOCK_RAY_COLONY.md) · [Phase transfer](CLOCK_RAY_COPY.md) · [Lean algebra](RayGerm.lean) · [Reproduce](check_ray_germ.py) · [Index](README.md)

In the previous contest a receiver could spend more to spread its settings inside a ring. That usually deprived the ring of enough energy to send the collective pattern onward. The successful rings transmitted the pattern, but their offspring had no way to inherit those spending choices.

**Here the same 64-port pulse carries both.** Each receiver stores two choices in a relationship between four angles. Changing that relationship preserves the phase differences that collect the energy. A recipient with compatible interactions inherits all 16 receivers' settings at the instant of transmission. It can subsequently change them.

| Property | Earlier phase model | With receiver memory |
|---|---:|---:|
| Oscillators | 64 | 64 |
| Collective binary choices | 16 | 16 |
| Additional receiver bits | 0 | 32 |
| Continuous phase directions at fixed labels | 48 | 32 |
| Smallest set revealing a collective parity under the settled ensemble below | 16 | 12 |
| Pulse energy before overhead | 65536 | 65536 |

The extra memory costs continuous freedom and changes which correlations can be observed. The new restoring forces and the read and write mechanism are supplied. Their actual physical cost is unknown.

## A place for the rule inside the motion

Use radians and the standard order-16 Walsh matrix $H$ from [RayCopy](CLOCK_RAY_COPY.md). For four blocks of phases $\theta=(p,q,u,v)$, put

$$A=(-H,H,I,-I),\qquad C=(I,I,-I,-I),\qquad z=A\theta,\qquad m=C\theta.$$

Thus $z=(u-v)-H(p-q)$ while $m_i=p_i+q_i-u_i-v_i$. Both survive a global rotation. The identities $AA^T=34I$, $CC^T=4I$ and $AC^T=0$ separate the two sets of angles. With $\kappa,\gamma\ge1$, take the dynamics between local updates to be

$$\dot\theta=\omega-\frac{\kappa}{34} A^T\sin(2z)-\frac{\gamma}{4} C^T\sin(4m).$$

Then $\dot z=A\omega-\kappa\sin(2z)$ as before, and $\dot m=C\omega-\gamma\sin(4m)$. Neither the new force nor a displacement $C^Ta/4$ changes $p-q$ or $u-v$. Conversely the equal and opposite kicks used for [calibration](CLOCK_RAY_SEEK.md) leave $m$ alone.

Assume componentwise $|A\omega|\le0.1\kappa$ and $|C\omega|\le0.1\gamma$. Stable centres are

$$z_j=\pi b_j+\tfrac12\arcsin((A\omega)_j/\kappa),\qquad
m_j=\tfrac{\pi}{2}k_j+\tfrac14\arcsin((C\omega)_j/\gamma).$$

Here $b_j$ is binary and $k_j\in\{0,1,2,3\}$. Use the nearest quarter turn to read $k_j$. Its low bit selects which output to follow. Its high bit selects the high spending rule. When an update changes $k_i$ to $k'_i$, set $a_i=(k'_i-k_i)\pi/2$ and shift by $C^Ta/4$, with the other entries of $a$ zero. The target changes branch and keeps its small offset. The four participating oscillators change by equal amounts with opposite signs between pairs. The previous packet rule decides when this happens.

Every joint label is feasible. On real lifts choose $x=p-q$ and $v$ freely. Set $y=z+Hx$, $q=v+(m-x+y)/2$, $p=q+x$ and $u=v+y$. This gives 32 free continuous coordinates and $2^{16}4^{16}=2^{48}$ discrete labels. These counts concern available states, not the entropy of a selected population. The free tangent rates can meet the earlier positive band for $u-v$ by choosing its rate first and using $H^T/16$ to obtain the rate of $p-q$. The two orthogonal normal components can then supply the allowed detunings.

## Why the original pulse suffices

At emission each port sends the same amplitude 32 as before. The received phase is the argument of $32e^{i\theta_l}+e^{i\phi_l}$, for an arbitrary unit-amplitude recipient angle $\phi_l$. The earlier cone bound gives error at most $\arcsin(1/32)<1/32+1/1000$ radians per port. No label is sent separately.

After calibration the sender's $z$ angles are within 0.052 of their binary centres. Its $m$ angles are within 0.03 of their quarter turns, as justified below. Each row of $A$ has 34 unit entries and each row of $C$ has four. After contact the recipient therefore lies within 1.35 of each intended binary centre and within 0.2 of each intended quarter turn. The latter is strictly inside the decoding interval of radius $\pi/4$. The same estimates hold for the sender if both take the common contact angle.

The first bound restarts the [earlier relaxation and calibration proof](CLOCK_RAY_SEEK.md). For the second, write $m_i=k_i\pi/2+\lambda+e$, with $|\lambda|<0.026$ the recipient's own detuning offset. Between writes,

$$\dot e=-2\gamma\sin(2e)\cos(2e+4\lambda).$$

Initially $|e|\le0.226$. Throughout this interval $\cos(2e+4\lambda)\ge0.8$ and $\sin(2e)/e>1$ away from zero, by the cubic sine bound. The field points inward, so $|e|$ decays at least as fast as its initial value times $\exp(-1.6t)$. A write leaves $e$ unchanged. The existing initial wait of 100 is more than sufficient to recover the 0.03 margin. No extra waiting period or separate subpulse is required.

All sites must have compatible port assignments and restoring laws. Recipient phases are arbitrary. Their natural frequencies may differ within the bounds. Removing the new restoring term while leaving a nonzero $C\omega$ causes the rule to drift across its decoding boundary.

## Selection now acts on a transmitted trait

Use the [same finite ring experiment](CLOCK_RAY_COLONY.md), including its random contacts, local flips, thresholds, 80895-unit collection window and one offspring per successful ring. As a sensitivity check one may divert up to $1/256$ of each otherwise public credit for maintenance without changing the packet update probabilities. The earlier sufficient work bound of 67902.504609375 then leaves at least 67637.26, still above 67584. Every impossibility bound based on insufficient work continues to hold. This gives a permissible deduction, with no claim that it covers real hardware.

Take a population of rings each starting on the brighter output with one high spender among 16. Stop each ring at firing or exhaustion. Let $S$ be its firing indicator and $X$ the high-spender fraction at stopping. The [earlier estimates](CLOCK_RAY_COLONY.md) imply

* $\mathbb E X>0.6$ because early complete takeover has probability above 0.6 and is permanent.
* $\Pr(S=1)>1/40$ and $\Pr(S=1,X>0)<1/20000$.
* By faithful transfer the newborn high-spender fraction in the offspring distribution is $x'=\mathbb E[X\mid S=1]<1/500$.

This is a population expectation, without a claim about the ratio in one small finite sample. The change decomposes as

$$x'-1/16=(\mathbb E X-1/16)+\frac{\operatorname{Cov}(X,S)}{\mathbb E S}.$$

The mean change inside parent rings exceeds **+53.75 percentage points**. The contribution from differential transmission is below **−59.8 percentage points**. The first quantity includes any internal changes before stopping. The second compares the resulting parent distribution with its offspring. There is no remaining transmission correction for this trait at birth.

All-low parents can now pass their spending rule through an arbitrary sequence of compatible sites. No high rule can appear by a spontaneous output flip. From every output configuration the previous conditional failure bound per site is below $10^{-12}$. With fresh local randomness, induction gives the following lower bound on the chance of reaching depth $L$.

$$\Pr(\text{reach depth } L)\ge1-L\,10^{-12}.$$

For a billion transfers this gives at least 99.9% **starting from an all-low ring**, assuming that many compatible sites and fresh supplies. A mixed parent of the specified kind has probability greater than $499/20000$ to produce an all-low child on its first attempt. A permanent lineage does not follow. For example, from a uniformly dim ring the event of no spontaneous flips over the whole window has positive probability and defeats transmission.

## A change in what can be seen

Fix the rates and receiver labels. Compare collective labels $b$ using uniform measure on each settled fibre of $(A,C)$ with no further updates. The velocity is the same across labels. Thus any statement about the initial marginal law holds for the entire settled histories of the same coordinates. Contact transients and known auxiliary phases are outside this comparison.

For an integer Fourier character to have a nonzero mean it must be constant on the kernel of the joint map, since translation by any kernel element preserves uniform measure. Such a character factors through the onto map to the 32 angles and has coefficient vector $A^Th+C^Tg$ for integer $h,g$. To depend on a collective bit it needs $h\ne0$. At index $i$ write $a=h_i$, $b_*=(H^Th)_i$, $c=g_i$. The four coefficients are

$$(c-b_*,\ c+b_*,\ a-c,\ -a-c).$$

Whenever $a$ or $b_*$ is nonzero at least two entries survive. If their support union contains six or more indices, at least 12 angles are needed.

For smaller unions the [support-product bound](CLOCK_RAY_COPY.md) forces the two support sizes to be four or five. Any support in a proper affine subspace of the binary four-space has even transform support, since translation by a nonzero orthogonal direction repeats the magnitudes in pairs. Four points always lie in such a subspace. Five points that span the space give transform support at least eight. Indeed after translating one to zero the other four form a basis, so varying the last sign in the transform makes at least one of each pair nonzero. The same argument applies in the reverse direction. Consequently both sizes must be four.

Equality in the support-product bound forces constant magnitude on each support, with transform magnitude four times the original. At every overlap at least three of the four entries survive. Each solitary index contributes at least two, giving at least 12 altogether. This proves that every fixed set of at most 11 angles has the same marginal law across collective labels by Fourier uniqueness. Receiver settings themselves can be visible to smaller groups.

The threshold is attained. In standard binary indexing take $h=g$ equal to the indicator of $\{0,3,12,15\}$. Then $H^Th=4h$. The coefficient blocks are $(-3h,5h,0,-2h)$, supported on 12 angles. Subtracting the fixed receiver contribution and known detuning reveals one collective parity. Before adding receiver memory the threshold was 16.

## Reproduce and scope

~~~sh
python3 -B check_ray_germ.py
python3 -B check_ray_colony.py
file="$PWD/RayGerm.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

Use Python 3.10+ and the Workshop Lean 4.36.0 environment. The [new check](check_ray_germ.py) imports [the original helper](check_ray_copy.py). Integer elimination tests all 4368 five-index sets that might support both vectors, finding 144 with a nonzero solution and minimum character support 12. The numerical relay tested 128 transfers and 2048 deliberately varied receiver writes. Peak errors were 0.502863 and 0.137595 radians. It tests the physical coordinates independently of the [funding checks](check_ray_colony.py). It is not a simulation of a billion transfers.

The 20 Lean lemmas check the joint coordinates, local write and contact bounds, selection algebra, a finite-depth induction and pieces of the visibility argument. The ODE analysis, Fourier argument and application of the earlier stochastic estimates are written reasoning. The model presupposes time, local logic and a compatible receiver architecture. It demonstrates inheritance of variable settings, leaving the origin and energetic feasibility of that architecture open.
