# Can a pair discover a useful rhythm mixer and afford to stay together?

[Shared wave](CLOCK_RAY_DUET.md) · [Private alternative](CLOCK_RAY_SHIELD.md) · [Lean](RayRoles.lean) · [Exact checks](check_ray_roles.py) · [Index](README.md)

The pair has two independent phase signs to protect. Selection for expected load alone favours unequal amplitudes. In this example a participant can profit by spoiling the best joint arrangement. Sharing resources removes that incentive **before** it makes continued membership worthwhile.

## Load and disturbance

Keep the shared wave model with independent fair signs $X,Y$, two independent private reports each, and one common path flip $Z$. Each flip has probability $1/4$. The partner reversal probability is $q=7/20$ and the path price is $1/64$. Now use independent uniform additive noise instead of bounded adversarial disturbance. In units scaled by 13 the common reading is

$$S=Z(aX+bY)+E,\quad a^2+b^2=169,\quad a\ge b\ge0,\quad E\sim U[-7,7].$$

The physical mixer weights are $a/13,b/13$. Each receiver sees only its own reports and this scalar. Local decisions adapt optimally to the weights without extra cost. The pair shares the cost of five paths equally. Each gives fraction $r\in[0,1/2]$ of its load return to the other. The transfer conserves total return and is enforceable by assumption.

Let $H=\max(0,7-a+b)$ and $L=\max(0,7-b)$. Measured in units of $1/14$ of the full third-report improvement, the two accuracy gains are

$$A=14-H,\qquad B=14-H-2L.$$

Here is the channel argument. The four equally likely noisy centres in ascending order have sign pairs $--,-+,+-,++$ for $(ZX,ZY)$. Their uniform intervals have width 14. Only adjacent intervals can overlap since $a\ge13/\sqrt2>7$. The overlap lengths are $2L,2H,2L$. On an overlap the two labels are equally likely. The first sign is ambiguous only in the middle, the second in all three. Multiplying each length by $2/(4\cdot14)$ gives the ambiguous probabilities. Whether a sign is known is independent of its value by reflection and of the common flip by fairness. A known noisy sign improves error by $3/32$ when averaged over the two private reports. An ambiguous sign gives no improvement. This also handles coincident centres.

For the weaker receiver the post-transfer score is

$$S_r=(1-r)B+rA=14-H-2(1-r)L.$$

The stronger receives $S_{1-r}$. For either score $s$, expected gain over the best private alternative is

$$(1-2q)\frac{3}{32}\frac{s}{14}-\frac3{128}=\frac{3(3s-35)}{4480}.$$

One private path is optimal by the decreasing pair gains in the private comparison. It beats guessing. We compare expected load, with no reward for matching any target ratio.

## When local improvements find the group optimum

The group mean is $S_{1/2}$. Its unique optimum is $(12,5)$, with raw scores $(14,10)$. This differs from the 2 to 1 worst-case spacing optimum. For **every** $7/24\le r<1$ the same point maximises $S_r$. In fact

$$10+4r-S_r\ \ge\ \frac{1-r}{17}\big((12-a)^2+(b-5)^2\big).$$

Expand the circle about $(12,5)$ to obtain $24(12-a)=10(b-5)+(12-a)^2+(b-5)^2$. Use $L\ge7-b$, and $H\ge[24(1-r)/17](7-a+b)$ since the multiplier lies in $[0,1]$. Substitution gives the bound.

Both members can find the optimum by small changes. As $b$ increases along the arc, below 5 the score rises with slope $2(1-r)$. Between 5 and 7 its slope is $1-2r-b/a$, strictly negative for $r\ge7/24$. Above 7 it is $-1-b/a$. These signs also hold for the stronger member with $r$ replaced by $1-r$ in the sharing range $[7/24,1/2]$. Thus on any ordered finite grid containing the optimum, either member trying both neighbours and accepting strict improvements reaches it in at most the initial grid distance in accepted moves. No designated decision maker is needed. This assumes the pair survives the search.

Below $7/24$ a small increase from 5 benefits the weaker member while hurting the pair. For an exact deviation rotate to

$$(a,b)=\frac{(12-10t-12t^2,\ 5+24t-5t^2)}{1+t^2}.$$

For sufficiently small positive $t$, the weaker member gains $t(14-48r-(34-20r)t)/(1+t^2)>0$ in score. This proves sharpness.

## When can both decline to leave?

The weak score increases weakly with sharing at every geometry. At $r=5/12$ its global maximum is exactly $35/3$, the private break-even score. **No mixer allows both members to gain strictly for any smaller transfer.** Above $5/12$ both gain at $(12,5)$. Under equal pooling each gains $3/4480$ per trial. This small surplus limits additional costs.

Equal random assignment of roles before commitment gives the same expected payoff as equal pooling for risk-neutral members who cannot leave after learning their role. Free exit afterwards breaks that equivalence. Even full pooling fails at equal amplitudes, where each score is 7. Immediate exit there prevents discovery. Neither the transfer rule nor survival through early losses has been derived.

## Verification

Lean checks the global quadratic bound, uniqueness, threshold algebra, monotonicity in sharing, rotation identities and a slope inequality. The probability argument and local search proof are written. Python integrates the optimal decision risk directly on each interval between endpoints for 415 rational mixers, then checks 10,375 transfer and mixer combinations. This is conditional selection on an existing shared crossing. It supplies no origin for the clock or molecular replication.

~~~sh
python3 -B check_ray_roles.py
file="$PWD/RayRoles.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~
