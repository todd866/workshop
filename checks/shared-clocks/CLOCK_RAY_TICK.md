# Can the oscillators trigger their own encounters?

[Finite readout](CLOCK_RAY_DWELL.md) · [Ancestry](CLOCK_RAY_KIN.md) · [Earlier random opportunities](CLOCK_RAY_OVERLAP.md) · [Lean](RayTick.lean) · [Checks](check_ray_tick.py) · [Index](README.md)

One combination of four angles keeps turning through every change of the learned relationship. Its crossings can trigger local opportunities. Under an explicit separation condition every site gets a turn, and the competitive effect of local learning survives even when some sites get more turns than others. With identical schedules two sites can block each other forever under the same rule.

This construction replaces the independent Poisson opportunity processes of RayOverlap. It supplies a counter, a collision rule, random decisions at the admitted crossings and continuous phase dynamics. It does not derive the existence or direction of time.

## A phase that survives every write

Use the RayDwell ring of even size $N\ge10$, with natural speeds $b_i(1,2,4,8)$ at site $i$ and alternating factors in $[1,1.1]$ and $[2.1,2.2]$. All three feedback rows sum to zero. The half-turn preparation at a write adds zero or $\pi$ to one angle. Hence the local circle variable

$$\psi_i=2(\theta_1+\theta_2+\theta_3+\theta_4)\pmod {2\pi}$$

has constant angular speed $30b_i$ and no jump on the circle. Count the continuous winding, ignoring the instantaneous preparation. A fresh arrival installs a label on the existing quartet and leaves its counter running. A common angular reference is not required across sites. Each must be able to count its own turns.

A site proposes a write **to itself** every $M=3{,}000{,}000$ turns, with arbitrary starting counter phases. Discard proposals within the first $G=11{,}000$ turns of setup. Also discard if any other site at ring distance one or two proposed in the preceding $G$ local turns, including simultaneous proposals. Even rejected proposals send a pulse. Assume immediate detection. Sites farther apart can update together since writes at one site use only the previous states within distance two and change only that site. No tie-breaker or global list is used.

The guard exceeds $11000(2\pi)/66>940$ model units. Therefore a surviving proposal has a complete clean RayDwell history for every possible sender, target and service partner. Their rolling windows need not start together. Each site can time readout using an unregulated row as before. The long guard protects every input even though their window lengths differ.

## A sufficient condition for access

For every ordered pair within distance two require

$$\operatorname{dist}(k b_j/b_i,\mathbb Z)>1/120,\qquad k=1,2,3,4.$$

If $j$ blocks two of five consecutive proposals of $i$, the two lags since the blocking pulses, measured in units of one proposal period of $j$, are both in $[0,Gb_j/(Mb_i)]$. This interval has length at most $11000(2.2)/3000000<1/120$. Subtracting the lags contradicts the displayed condition. Four neighbours can block at most four proposals. After setup every five consecutive proposals therefore contain an admission. All sites update within a bounded duration, called a sweep below only for analysis.

For example repeat $(101,211,103,217,106,219)/100$ on a ring of size divisible by six, at least twelve. The minimum distance is $2/219$. Strict slack allows small independent perturbations, including incommensurate rates. Conversely repeat $(101,211)/100$ with aligned counters. Distance-two neighbours always pulse together and every proposal is rejected. This failure belongs to this particular collision rule. The sufficient condition need not be necessary.

## Selection at the crossings

At an admission draw an independent event with weights $m,a,s$ divided by $1+s$, where $m+a=1$ and $s=1/200000$.

* A fresh draw pays with probability half and, conditional on paying, takes one of the six row/sign labels uniformly.
* An ordinary copy takes the label decoded from a uniform neighbour's waveform.
* A resource attempt samples a uniform neighbouring sender. That sender samples either of its neighbours for service with equal chance. The target copies the sender with the RayDwell power-dependent probability and otherwise keeps its label.

The successful readout is exact for the discrete label. The resource probability is within $\eta=10^{-4}$ of the settled value. There is no sender matching by label. These are assumptions about access, hardware, preparation and budgets inherited from RayDwell. The origin of proposal instants has changed.

## Why a speed advantage does not decide the sign

Use a neutral comparison at exactly these deterministic admissions, holding on resource events. Initialise its ancestry partition from the stationary neutral construction of RayKin with independent fresh labels on its source classes. Each individual site's expected payment indicator is $1/2$. Every pair at distance $k$ shares a source with probability

$$C_k=(r^k+r^{N-k})/(1+r^N),\qquad a=2r/(1+r^2).$$

Crucially these two facts survive **each individual update**. Process simultaneous disjoint writes in any order for this calculation. Their independent marks and disjoint write dependencies give the same outcome. Untouched pairs keep their law. A pair with one updated end has new sharing probability $[s C_k+a(C_{k-1}+C_{k+1})/2]/(1+s)=C_k$. A reset starts a distinct source. Labels remain independent across distinct sources since neutral decisions are blind to them. This argument needs no invariance of the entire joint law.

For a specified target let $H$ be the probability that it, a chosen sender and the sender's other neighbour all share a source, averaged over sender direction. Then $0\le H\le C_2$. As in RayKin, the mean ideal resource increment at this target is

$$D=\tfrac18[(C_1-H)/4-(1-C_1)/8].$$

The baseline drops out because each site's mean is half. The service bonus requires the sender and its other neighbour to share a draw different from the target's. Therefore at every admission $D\ge1/960$ for $a=12/13$ and $D\le-1/256$ for $a=5/13$. The position of the target in the schedule does not enter these bounds.

## From individual admissions to elapsed time

For any fixed counter schedule and arbitrary actual initial history, couple the actual and neutral labels through common event marks and fresh draws. If the largest disagreement probability over sites is at most $B$, an updating site has disagreement probability at most $(aB+s)/(1+s)$. Starting at one, after each sweep this bound contracts toward $s/(m+s)\le65\cdot10^{-6}$. Sites updated repeatedly during a sweep obey the same upper bound. Thus the limiting error in the expected resource increment is bounded by $6(65\cdot10^{-6})+\eta=49/100000$ using the union bound on three sites and integrands of magnitude at most one.

Write $u_i$ for expected payment minus one half. On an update its new value is

$$u_i'=\frac{a(u_{i-1}+u_{i+1})/2+s u_i+s D_{\rm actual}}{1+s}.$$

A common lower bound $B$ therefore improves to $(1-m/(1+s))B+sD_{\min}/(1+s)$ after a sweep whenever $B$ is below the fixed point $sD_{\min}/m$. The analogous upper bound holds for negative drift. Use the preceding error with arbitrarily small extra slack after sufficiently many sweeps. The limiting lower bound in the frequent-copy case exceeds $3\cdot10^{-8}$ and the limiting upper bound in the frequent-arrival case is below $-2\cdot10^{-8}$. These expectation bounds are uniform in the starting history and counter offsets satisfying the access condition.

They also give almost-sure bounds on elapsed-time averages. Fix a block duration beyond the uniform settling bound for those strict margins. Conditional on the history at the start of block $j$, the expected average payment in block $j+1$ obeys the same margin, by integrating the pointwise bounds. For odd and even measured blocks separately, subtract these conditional expectations. Each subsequence consists of bounded martingale differences since the preceding measured block ends at the conditioning time. Their averages tend to zero almost surely by the bounded martingale difference law of large numbers. A final incomplete block is negligible. Thus the long-run lower average occupancy is at least $1/2+3\cdot10^{-8}$ for frequent copying and the upper average at most $1/2-2\cdot10^{-8}$ for frequent arrivals.

The margins are tiny and no useful convergence time is asserted. Faster sites need not receive the same number of opportunities. The result uses target-side updates, bounded access gaps, a guard independent of learned labels and the specified local resource rule. The oscillator law already assumes a time parameter. The irreversible write and its energetic implementation remain open.

## Checks

~~~sh
python3 -B check_ray_tick.py
file="$PWD/RayTick.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

Eleven Lean lemmas check phase algebra, guard and separation bounds, the five-slot counting step, pair and sweep algebra and final margins. The dynamical and probability arguments are written. Python uses rational turns, checks 86,400 proposed slots with 85,096 admissions, verifies the blocked control and tests the pair recurrence and margins. These are schedule and algebra checks, not numerical evidence of the tiny selection shift.
