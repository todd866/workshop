# Can competition select a balanced split for a shared clock?

[Copying a split](CLOCK_RAY_STAMP.md) · [Random routes](CLOCK_RAY_LOOP.md) · [Population argument](CLOCK_RAY_BUFFER.md) · [Lean](RayFoundry.lean) · [Checks](check_ray_foundry.py) · [Index](README.md)

Start forty wheels with an independent local choice of left or right. Allow every assignment, even all forty on one side. Let a family reclaim part of its remaining kinetic energy when its wheels retire. **A 20–20 split eventually displaces every uneven split in this model.** No one counts how many wheels join either side. Each of the 68,923,264,410 unordered balanced splits works equally well. The winners agree on a collective phase convention while retaining 39 independent frequencies almost surely.

The mechanism needs a direction of motion shared within the incoming family. Randomly reverse each whole family and the result survives. Randomly reverse each wheel independently and **all assignments tie exactly**, even at finite trial length. Neither preparation gives a population-wide clock.

## A founder without a given assignment

Use the two-output apparatus of [RayStamp](CLOCK_RAY_STAMP.md) with one unset binary selector per input. At assembly wheel $i$ has uniform angle $\theta_i$ and a separate independent uniform local marker $\phi_i$. A half-turn comparison of $\theta_i-\phi_i$ sets $g_i=+1$ or $-1$. A controlled toggle on a blank selector retaining both angles is reversible. The sign is fair even conditional on the wheel angle. Independent choices give every labelled assignment probability $2^{-40}$. The selectors need no leader or shared phase. They do need a preparation event, an oriented comparison and a blank state.

Feed the two sums $P,N$ to the difference shaft $D=P-N=g\cdot\theta$. At its first crossing of an independent uniform stop, a matched elastic contact removes the normal velocity as in [RayDock](CLOCK_RAY_DOCK.md). For raw rates $v$ the outgoing rates, up to a common scale, are

$$w_i=v_i-g_i(g\cdot v)/n,\qquad n=40.$$

The two sums now have the same speed, possibly zero. The setting $x=D$ is uniform initially. Conditional on the incoming normal angle and rates, the transverse angles remain uniform by translation, including at this first crossing. Zero incident speed is a null event for the continuous inputs. In later generations [the two impacts](CLOCK_RAY_STAMP.md) transfer the signs to two new families, followed by [phase transfer](CLOCK_RAY_ORDER.md) with fresh raw rates. Assume correct sign decoding, the stated independent phase errors and pooled expected reproduction. The apparatus can now obtain its first pattern from local choices. Its two outputs, gear operations, selectors and switches are still supplied.

## What pays for balance?

Each incoming family has kinetic energy $E=1/1000$ after common normalization. Draw the magnitudes independently uniform on $[1,2]$, with one common sign per family. When the donor retires, strip off any new normal movement from transmission with a matched sink. The remaining transverse rates are its original projected rates. Return a fixed fraction $\eta\in[1/2,1]$ of their kinetic energy to the family budget. Treat the normal sinks as inaccessible, with no second credit for the same motion. The mechanics conserves energy across the impact. The accounting distinction between reusable and lost energy is an assumption.

Write $s=\sum_i g_i$. By projection the discarded fraction at formation is $(g\cdot v)^2/(n\|v\|^2)$. By exchangeability the diagonal entries of $\mathbb E[vv^\top/\|v\|^2]$ are $1/n$ and all off-diagonal entries equal $a$. Since $\|v\|^2\le4n$ and $\mathbb E[v_i v_j]=9/4$ for different wheels, $a\ge9/(16n)$. Expanding the quadratic form gives the expected credit

$$R(s)=\eta E\left[1-\frac{1+a(s^2-n)}{n}\right].$$

For a positive imbalance $s\ge2$ a single majority wheel changing sides increases this credit by $4\eta E a(s-1)/n$. Every uneven assignment has such a neighbouring improvement, up to swapping the two sides. This comparison concerns expected output. The population proof uses selection among founders and accurate copying, without requiring a wheel to calculate the change or an actual mutation process.

## Check the other payoffs

Use [RayLoop](CLOCK_RAY_LOOP.md) with $T=4,194,304$ local turns and joint probability $\lambda\in[1/4,0.27]$. Keep the first two types, independent pickups A and identical wheels B. Type C includes **all** assignments and assortative encounters condition on type alone. Each C family pays $40/10000$ for one addition per wheel into two accumulators starting at zero, $1/1000$ incoming kinetic energy, $1/5000$ upkeep and $1/4000$ for the copying pulse. The total debit is $109/20000$ before the credit. Costs of the extra recovery equipment and selector preparation beyond this budget are unpriced.

* **Joint exchange.** Give each family an independent uniform angular mounting offset added equally to both readings per encounter. Even with an empty side the two reported angles are then $(U,U-x)$ for uniform $U$ before readout noise. Give every addition the same independent symmetric error law bounded by $0.1$ radian. Only the total number of additions matters to the relative error. The [two-gate formula](CLOCK_RAY_TREE.md) therefore depends on settings alone within C. It uses 80 errors for C against C and 40 for C against B. The first coefficient stays at least $2/9$ since $(199/200)^{80}>1/2$. The bound $0\le b\le1/36$ on the second coefficient is unchanged. This is an instantaneous exchange, even for a stationary pair. No completion bonus is attached to turning.
* **Local storage.** Sample successive full turns of a uniformly chosen pilot, using its absolute speed. A stationary individual wheel has probability zero. The random serial gates and finite store give $L_g=\mu-B_0-e_g$ with the same $\mu,B_0$ for every assignment. Mandatory Fourier indices are multiples of the deleted-pilot sign vector. Independent sign flips of the gate coordinates preserve the Fourier weights since the gates are even. Thus $B_0\le2^{-40}$ is common.

For completeness, the extra loss satisfies $0\le e_g\le10/(8T)$ uniformly. In the [density estimate](CLOCK_RAY_LOOP.md) append zero at the pilot and multiply each integer index by its corresponding sign. For an extra index two nonpilot integers differ. Choose one at distance $d\ge1/2$ from their nonpilot mean. With the other raw variables fixed change the pilot input to its projected value $X$. The inverse Jacobian is $40/39$. Its range as the two free inputs vary has length at most one, and $|X|\le4$. At fixed nonzero $X$ the slope magnitude of the frequency combination in the chosen input is $d/|X|$. The normalized squared Fourier window has unit-interval integral $1/T$. Thus its conditional average is at most $(40/39)(1+4/d)/T<10/T$. Sum against weights of total mass at most $1/8$. A common reversal of the raw vector gives the same estimate.

For any two imbalances with $s^2+4\le t^2$, at **every** setting and in the same population environment, the net advantage of $s$ over $t$ is at least

$$\frac{4(1/2)(1/1000)(9/640)}{40}-\frac{10}{8T}
=4.05101776123046875\times10^{-7}>\delta=\frac1{2500000}.$$

The advantage is small. A systematic extra cost of this order that depends on the assignment could undermine the guarantee.

## Selection while the phase distribution changes

Fix a balanced template and an unbalanced rival. They begin with identical masses and densities. At each generation let their pointwise net returns be $G(x)$ and $F(x)$. Both lie in $(0,1/3]$ by the local contribution and the gate bounds. Since $F+\delta\le G$, we have $F\le qG$ with $q=1-3\delta$. Weight the two densities by their respective returns, then apply the same positive linear phase-copying operation and common population normalization. Induction gives an unbalanced density at most $q^k$ times the balanced one pointwise after $k$ generations. The payoff environment may change every generation.

The initial balanced fraction within C is $\binom{40}{20}/2^{40}\simeq0.12537>1/8$. Summing the pointwise comparisons bounds the unbalanced-to-balanced odds by $7q^k$. At $k=5,500,000$ this is below $1/99$ because $q^{10000}(253/250)\le1$ and $(253/250)^{550}\ge694$. Thus **more than 99% of C is balanced by that generation**. This conservative bound neither specifies the actual crossing time nor guarantees survival in a finite population. No time cost for waiting on slow wheels enters the contest.

## Does C beat the other two types?

Yes under the previous seeding assumptions. Start with positive shares of B and C, uniform C settings and half assortment by type. Let $z$ be one assignment's first cosine moment, $m$ the pooled C moment and $s_0$ the smallest moment among assignments. Each assignment receives a positive seed from B. Its even density stays decreasing with angular distance from zero by the [RayBuffer argument](CLOCK_RAY_BUFFER.md). The common joint component gives covariance at least $m(1-z)^2/512$ between cosine and fitness. The added credit is constant within each assignment. With mean return at most $1/3$ and copying factor at least $1-1/65536$, every next moment is bounded below by

$$(1-1/65536)\left[z+3s_0(1-z)^2/512\right]
\ge(1-1/65536)s_0[1+3(1-s_0)^2/512].$$

The last comparison uses $0\le s_0\le z\le1$. There are finitely many assignments. The minimum therefore obeys the earlier scalar recurrence and eventually stays above or at $0.9$. The pooled joint premium then reaches at least $9/50$ relative to $9/64$. Ignoring the credit, C beats A and B respectively by at least

$$\lambda(9/64)(9/50)-109/20000-1/2048,$$
$$(1-\lambda)(7/8)(17/256)-\lambda(17/128)-109/20000-1/2048.$$

Each exceeds $1/3000$. The rival-to-C ratios contract and C tends to full share. Balanced survivors turn at half their total incoming rate, with 39 rationally independent frequencies almost surely by the hyperplane argument in RayLoop. The two sums in each family share a rate. Different families need not run at the same speed.

## What removes selection?

With independent fair directions on the incoming wheels, take any signed raw vector $v$ and flip its coordinates by $g$. Then $\operatorname{proj}_g(g\odot v)=g\odot\operatorname{proj}_{\mathbf1}(v)$. The input law and recovered energy are invariant. Reflect the corresponding uniform field offsets too. Even gates give identical local storage, including repeated receivers. The joint law is already common. Every template ties at every trial length. With common direction but zero recovery, all templates tie in the long-trial limit because the extra Fourier losses vanish. And without B or another seed, uniform settings remain uniform. Wiring selection alone does not start the collective phase preference.

## Verification

[RayFoundry.lean](RayFoundry.lean) proves the projection and covariance identities, scalar bounds, pointwise domination under a common positive homogeneous update, block inequalities and moment comparison. The physical and probability reductions, use of previous results and combination of the block bounds at 5.5 million generations are written arguments. [Python](check_ray_foundry.py) checks exact small grids, paired direction controls, margins and the finite odds arithmetic. The small discrete grids check moments only. The continuous sampling estimate is analytical.

~~~sh
lake env lean -j1 -DwarningAsError=true RayFoundry.lean
python3 -B check_ray_foundry.py
~~~

Use Lean 4.36.0 with Mathlib and Python 3.10 or later. This establishes conditional selection of a balanced template among freely assigned switches. The apparatus, inheritance conditions, common direction within a family, renewal and asymmetric access to spent energy remain physical inputs.
