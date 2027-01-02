# Can two populations protect different rhythms through one shared wave?

[Private and shared paths](CLOCK_RAY_SHIELD.md) · [Lean](RayDuet.lean) · [Exact checks](check_ray_duet.py) · [Index](README.md)

Two populations already transmit independent collective phase signs. In this model a shared real amplitude can protect both without requests, arbitration or a leader. Equal mixing fails the competitive test. **A 2 to 1 amplitude ratio uniquely maximises the disturbance margin**, up to relabelling and sign conventions. At weaker disturbance a range of ratios wins.

## What is supplied

Take two independent fair signs $X,Y$ on existing rhythms. Each receiver has two private reports of its own sign, each independently reversed with probability $1/4$. No receiver sees its neighbour's reports. One shared path carries

$$S=Z(aX+bY)+E,\qquad a\ge b\ge0,\quad a^2+b^2=1.$$

The independent common sign $Z$ reverses with probability $1/4$. Both receivers read the same scalar with unknown additive disturbance $|E|\le d$. Require performance for every disturbance rule acting on the clean transmitted scalar, including zero disturbance. Measure $d$ before splitting, or in equivalent rescaled units at the receivers.

The ideal mixer retains the other port $aY-bX$. The two powers sum to $X^2+Y^2$. An equal output splitter with a blank input gives each receiver $S/\sqrt2$ before rescaling. Only the linear mixing stages are claimed reversible. The shared line can carry four distinguishable amplitudes. We price long paths equally and assume local taps, alignment, restoration, decoding and extra precision have no differential cost. We supply a crossing at which the sources can be combined. This does not explain how that crossing arose.

Use the [previous load and prices](CLOCK_RAY_SHIELD.md). Each receiver commits before its later partner independently reverses the source with probability $q$. Agreement earns one unit through constructive interference. Each installed path costs $1/64$, so each pays for 2.5 paths. Compare average return with private installations for $1/3\le q\le1/2$. The private majority improvement from one to three paths is $3/32$, and subsequent pair gains decrease. Thus one is optimal among positive fixed private counts. It also beats guessing throughout the winning range below.

## Sharp competitive threshold

A fixed mixer with suitable local decisions strictly beats the private optimum for every allowed disturbance exactly when

$$q<3/8,\qquad d<\min(b,a-b).$$

To see this, write $U=ZX,V=ZY$. The four levels are $\pm(a+b),\pm(a-b)$. Their smallest spacing is twice the stated margin. Below it, nearest-level decoding recovers both noisy signs. Each receiver now has three independent reports of its own sign. Its majority error is $5/32$. At zero disturbance even access to both noisy signs cannot improve this because the other noisy sign is independent of the target, its private reports and $Z$.

For mean error reduction $g$ relative to one path the net gain is

$$G=(1-2q)g-3/128.$$

Full decoding gives $g=3/32$, so the gain is positive exactly below $3/8$. At $q=1/3$ the gain is $1/128$ per receiver. That is the entire allowance for extra hardware costs there. The improvement over the earlier arbitrated spare is $(1-2q)9/512$ under these prices.

At or above the spacing boundary the following allowed disturbances defeat every local decision rule.

* If $a>b$ and $b\le d$, round to $aU$ using the sign of the scalar. Only the first receiver gets a third report. The mean gain in accuracy is $3/64$.
* If $a-b\le d$ and $b>0$, map the two inner levels to zero, keeping the outer levels. This includes equal mixing. Equal source signs give both receivers a third report. Opposite signs give neither any extra individual evidence. Each case has probability one half and is independent of either individual's sign and private errors. Again $g\le3/64$. For $b=0$ the first receiver alone already has the entire signal.

Thus $G\le-1/128$ in these adverse cases. The worst-case criterion matters. Random disturbance need not realise these collapses.

A margin $m$ requires $b\ge m$ and $a\ge2m$, hence $5m^2\le1$. Equality forces $(a,b)=(2,1)/\sqrt5$. This is ordinary four-level amplitude spacing. The competitive implication here depends on what the receiver can afford. As a control, even the best single binary function of $(U,V)$ gives mean error $13/64$ with the private pairs, as checked by enumeration. Randomised encoders independent of the sources except through these inputs cannot improve this bound since revealing their random seed reduces them to a mixture of deterministic cases. Interactive routing uses different information.

## Scope and reproduction

The shared path protects two distinct signs. It supplies neither copying of an entire attractor nor a mechanism for evolving the mixer. The result compares available strategies by expected load return. It gives no historical ordering for the origin of life.

Lean checks power conservation, separation, the sharp margin and its equality case, the collision alternatives and payoff algebra. The channel arguments and private optimum are written proofs. Python enumerates exact decision risks, 16 binary functions and 5,150 integer coefficient pairs before normalisation.

~~~sh
python3 -B check_ray_duet.py
file="$PWD/RayDuet.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~
