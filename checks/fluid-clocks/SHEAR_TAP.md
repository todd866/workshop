# Can costly local connections create a shared timing signal?

[Lean checks](ShearTap.lean) · [Finite and numerical checks](shear_tap.py) · [Earlier shared-time comparison](SHEAR_SCALE.md)

Two banks start with independently firing oscillators. There is no list of paired readings. Each source can divert part of its pulse into a second path. A receiver integrates the actual overlapping fields, including accidental overlaps. Its load rewards a useful three-way correlation. A contributor keeps less of its pulse than a neighbour that uses the output for free.

**With two founders per group, the connection spreads from any positive share in this model.** A contributor can divert anywhere from one sixth to one quarter of the pulse energy. Its exact setting can change every generation. In a group containing both types, the noncontributor always earns more. Across groups the contributor has higher expected reproduction.

Changing how groups form changes the outcome. For eight members and a 20% diversion, with load gain adjusted for each group's mean response, the exact contest gives

| Founders per group | Outcome in the infinite population |
|---:|---|
| 2 | Contributors spread from any positive share. |
| 4 | Contributors spread above 28.2691% and decline below 28.2690%. |
| 8 | Contributors decline from every interior share. |

The four-founder boundary is approximately $0.282690422574$. A population can benefit from a convention it cannot acquire through rare introductions.

**Scope.** The shared events come from a split pulse. The model supplies the possibility of that connection, two receiving paths, a common load, a finite observation window and the way founders reproduce. It does not supply a trigger schedule, a group leader or a comparison of clock readings. It retains physical time. The reversible part is the oscillators and local scattering. Fresh preparation, occupation of empty channels and differential reproduction have no closed reversible implementation here.

## A local source and a reversible connection

Let $D\ge8$ be the number of signal components. The load example uses $D=d^3$. Each group has $D$ members with three sources on each of two sides, so there are $6D$ sources. A source rotates at $p_i$ turns per unit time with independent uniform initial phase. It launches a packet at each positive crossing of its own mark. Use a unit launch window and capture the entire tail of every packet it admits. As $0<p_i<1$, a source fires with probability $p_i$ and its conditional firing time is uniform. This describes an ensemble of windows. No independence between successive windows of a deterministic trajectory is assumed.

On each side of each member choose the three rates

$$p_j=\tfrac12+\tfrac14\cos(\phi+2\pi j/3),\qquad j=0,1,2.$$

Angles may vary between triples. The sum is $3/2$ and the sum of squares $27/32$. These two moments are the only reasons for that choice. The mean event count is $M=3D$. Rates need not agree across sides.

Each emitted pulse carries a unit row
$v_i=(1,e^{i\theta_i},\ldots,e^{i(D-1)\theta_i})/\sqrt D$
and a scalar carrier $\xi_i=e^{i\psi_i}$. Two further rotors with independent uniform initial angles provide these phases at the local crossing. Their speeds can differ. Conditional on firing times the marks stay independent and uniform. Thus $\mathbb E(v_i^*v_i)=I/D$. This is an assumed harmonic encoder. No external shear is needed to generate these particular rows.

For diversion fraction $r$ use $a=\sqrt{1-r}$, $b=\sqrt r$. The two-port scattering law is

$$(x,y)\mapsto (ax-by,bx+ay).$$

It conserves squared norm. Negating $b$ inverts it. The other input starts empty, so the occupied outputs are $ax,bx$. For a source on the opposite side swap the two output labels. All six sources of a member use its $r$. Define $h=2\sqrt{r(1-r)}$, and let $z$ and $u$ denote the member averages of $h$ and $h^2$ respectively.

With equal path lengths, the arms of a split packet start together. At a jump in the two isolated fields the real inner product of their jumps is positive for a split packet and zero for an unsplit packet. Independent continuous onset times exclude accidental simultaneous edges almost surely. This identifies common boundaries without matching an event label. Counting edges gives a common local order once the direction of evolution is specified. Finite edge resolution is a separate issue. The fitness calculation below never detects jumps.

The edge record ignores both private angles on every source. All $12D$ such initial angles can still evolve independently. Even at fixed event times the marks influence the integrated field. The connection creates a shared local event while the underlying oscillators keep different phases. Exact event coincidence requires the equal-path idealisation. The return survives some path error.

## What the load measures

For a fired source write $f_i(t)$ for a unit-norm rectangular packet of duration $w=1/D$ starting at the firing time. Unfired sources contribute zero. With the actual left and right amplitudes $a_i,b_i$, take

$$X(t)=\sum_i a_i\xi_i f_i(t)v_i,\qquad Y(t)=\sum_i b_i\xi_i f_i(t)v_i,\qquad C=\frac{2D}{M}\int X(t)^*Y(t)\,dt.$$

The sums are readouts of separate incoming channels. Any common linear attenuation can be included in the calibration. Norm conservation applies at the splitters, not to these unnormalised sums. The integral includes all cross terms. It uses no sample indices.

Use the [hidden triangle source](SHEAR_LOOP.md#where-the-task-comes-from) with one coarse triple, correct routing and side $d$. The $D$ digits label triples in that construction. Wire the entries of $gC$ as coefficients of the trilinear output, including the source scale $\gamma/d^3$ in the gain. The reduction of squared mismatch at the unit load, divided by the ideal improvement $\gamma^2/d^3$, is

$$W=\frac{2g}{D}\operatorname{Re}\mathbb E\operatorname{tr} C-\frac{g^2}{D}\mathbb E\|C\|_F^2.$$

The oscillator marks are independent of the job signs. This uses the earlier moment law and holds for any coefficient matrix. The integral can be evaluated by streaming the two fields into that contraction. The physical efficiency of a circuit implementing the contraction is open. Costs below are in these relative units at fixed size.

## Accidental overlaps and the power calculation

For two independently firing sources the expected squared packet overlap conditional on firing is

$$\eta=2\int_0^w(1-t)(1-t/w)^2dt=2w/3-w^2/6.$$

Set $\beta=D\eta$ and $A=(D-(9/16)(1+\beta))/M$. The exact response is

$$\frac{\operatorname{Re}\mathbb E\operatorname{tr} C}{D}=z,\quad P=\frac{\mathbb E\|C\|_F^2}{D}=z^2+Au+\beta,\quad W=2gz-g^2P.$$

Here is the expansion. Put $s_i=a_i b_i$. The rates give $\sum p_i s_i=Mz/2$, $\sum p_i s_i^2=Mu/4$, $\sum p_i^2 s_i^2=(9/16)Mu/4$ and $\sum p_i a_i^2=\sum p_i b_i^2=M/2$. Terms with different source indices vanish in the mean by carrier independence. In the squared norm only two index pairings survive, since the number of conjugated and unconjugated occurrences must agree at each source. Count the all-equal case once. Distinct source projectors have mean inner product $1/D$, and a single cross outer product has squared norm one. Thus

$$P=\frac4{M^2}\left[D\sum_i p_i s_i^2+
 \left((\sum_i p_i s_i)^2-\sum_i p_i^2s_i^2\right)
 +D\eta\left((\sum_i p_i a_i^2)(\sum_i p_i b_i^2)-\sum_i p_i^2s_i^2\right)\right].$$

The last term prices accidental overlap. Real random signs in place of the scalar carriers would allow an additional pairing. A complex phase or a uniform fourth root of unity avoids it.

## Why the privately costly connection spreads

Use mean reproductive weight $1+W-r/2$. The baseline is a reserve. The private cost represents the fraction of a member's energy diverted from local use at a conversion rate of one half. The whole group receives the same load benefit. In any mixed group the noncontributor thus earns $r/2$ more than the contributor.

Form each group from $F$ independently drawn founders of equal share, $F$ dividing $D$. Each founder transmits its connection type to its descendants. Contributors may redraw their strength in $[1/6,1/4]$ at founding. This assumes inheritance of a class of wirings. After group production pool offspring and repeat. Use an infinite population and long-run mean load returns. The gain for a group is a real number set before the job. Two policies of interest are fixed $g=1/2$ and the best mean gain $g=z/P$, giving $W=z^2/P$. The latter needs calibration.

For two founders and even $D\ge8$, $5/8\le\beta\le2/3$, $0\le A\le1/3$, and every contributor has $h\ge0.74$ and $h^2\le3/4$. Compare a focal contributor with a focal noncontributor at the same distribution of partners.

| Other founder | Focal contributor, fixed half gain, after private cost | Focal noncontributor, even with best gain |
|---|---:|---:|
| Noncontributor | $>1/100$ | $0$ |
| Contributor | $>3/13+1/100$ | $\le3/13$ |

The entries omit the common reserve. Substitute $z=h/2,u=h^2/2$ for one contributor and $z=(h+k)/2,u=(h^2+k^2)/2$ for two. For example a noncontributor with one contributing partner has $z^2\le3/16$, so $z^2/P\le(3/16)/(3/16+5/8)=3/13$. The bounds allow either common gain policy above. All weights are positive under those policies. Averaging over the partner gives a gap greater than $1/100$. The noncontributor's weight is at most two. Contributor odds therefore multiply by at least $201/200$ at every generation. This proves invasion and convergence to full participation from any positive starting share. With zero initial share and no mutations, nothing starts.

**Two different failures.** If all sources keep the same phase vector, every realised cross table has rank at most one. Completing the square on its range bounds return by $1/D$, even for gain optimised separately per job. Fully connected groups with diverse marks at half gain beat that bound after paying their private costs. If packet width instead stays fixed as $D$ grows, the accidental term grows proportionally to $D$ and even best mean gain cannot sustain a fixed positive cost. A width of $1/D$ is an explicit bandwidth assumption.

## When mixing founders prevents invasion

For $D=8$ take $r=1/5$ and best mean gain. If fraction $x$ contributes then $z=4x/5$, $u=16x/25$, $A=1811/6144$, $\beta=31/48$. Put $Q(x)=z^2/P$. When $j$ of the other $F-1$ founders contribute, the expected focal advantage is

$$\Delta_j=Q((j+1)/F)-Q(j/F)-1/10.$$

At population share $p$ its mean is the binomial average with parameters $F-1,p$. Both differences for $F=2$ are positive and all eight for $F=8$ are negative. For $F=4$ the first is negative and the other three positive. Dividing the average by $(1-p)^3$ gives a strictly increasing polynomial in the odds on the positive axis, with a unique zero. The exact-rational bisection in the code brackets its share between $0.2826904225739$ and $0.2826904225749$. These are frequency dynamics, with no finite-population survival guarantee.

More generally a lone contributing founder has best return strictly below $4r/(\beta F^2)$ since $z^2=4r(1-r)/F^2$ and $P\ge\beta$. Thus $\beta F^2\ge8$ blocks invasion by any single strength $0<r\le1$ against silent noncontributing groups. Matching the conversion cost matters.

## What if the two paths differ?

Allow every arm an extra delay in $[0,w/1000]$, independent of event times and marks. Hold the emitted vector during transport and retain the full tails. The new mean trace per component is between $0.999z$ and $z$. The self-overlap of each rectangle is at least $0.999$. Consequently the same-source and distinct-projector terms in the power calculation lie between $0.999^2$ and one times their old values.

For unrelated sources the onset difference density $(1-|s|)_+$ is 1-Lipschitz. Translating it by at most $w/1000$ changes the overlap integral by at most $(w/1000)(2w/3)$, using the integral of the squared triangular packet kernel. Thus the shifted $\eta$ is between $0.999^2\eta$ and $1.001\eta$. Every summand in the expanded power is nonnegative, so these same bounds hold for the power ratio.

Since $P\le2$, fixed half gain loses at most $0.0015$. The best comparison return increases by at most $0.003$ since $z^2\le P$. The two-founder advantage still exceeds $1/200$. This does not promise exact jump matching under nonzero delay, and the four-founder numerical threshold was computed at zero delay.

## Reproduction and proof scope

See [Workshop reproduction](README.md#reproduce-the-results). The 25 Lean statements check the local rotation and inverse, phase pairings given index balance, moment and power algebra, gain and range bounds, invasion margins, odds iteration, delay inequalities and two negative controls. The oscillator ensemble, overlap integrals, statistical expansion, receiver map, population sampling and their connections are written arguments.

The Python script directly sums 13,824 small fields with exactly representable Gaussian integer amplitudes. It checks 606 delay integrals by exact piecewise cubic quadrature, 17,820 rational founder comparisons across six sizes, and all founder differences in the eight-member example. A separate seeded simulation integrates the actual fields between pulse edges in 2,400 jobs per composition. With four contributors out of eight it obtained mean trace per component 0.3978 versus 0.4 and power per component 0.89729 versus 0.90016. These simulations check the implementation and do not prove the continuum identities.
