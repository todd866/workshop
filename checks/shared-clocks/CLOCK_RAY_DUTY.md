# Can a population give continuous service when every link fails?

[Reversible register](CLOCK_RAY_RATCHET.md) · [Local springs](CLOCK_RAY_TETHER.md) · [Lean](RayDuty.lean) · [Checks](check_ray_duty.py) · [Index](README.md)

**Two finite registers can sustain continuous service by going offline at different times.** In the example below, a sufficient set of timing offsets occupies 54.47% of a cycle. Coincident outages defeat service. So do incommensurate cycle lengths over an unlimited horizon. The selected property would be a common period with room for different phases.

## Change the failure rule

Previously the first interruption ended an edge's useful life. Here the mechanics keep running, each store clips at zero and capacity $C=2/9$, and unmet demand is lost. Each of the three ports still demands $q=2/9$. A pair of links has two unit incident power budgets and six stores. Each runs its own load continuously. A common task succeeds whenever at least one link supplies all three demands. We allow duplication, with no additional storage or handoff delay. This comparison holds resources constant across timing offsets.

For each two-site link keep the speed and filter assumptions in RayTether, with mean speed $v=13/10$ and nonzero meeting speed gap $d$. At each coincidence advance a cyclic register of size $M\ge2$, with exactly one free state. A bound interval lasts $H=\pi/\sqrt2$ and preserves absolute speed gap at its endpoints by the harmonic energy identity. A free interval lasts $F=2\pi/d$ and does likewise. Thus free flights start exactly

$$T=F+B,\qquad B=(M-1)H$$

apart, irrespective of the initial register at a meeting. This is a period of the **operating mode**. The absolute oscillator angles and store contents need not repeat. All service guarantees below start with the filter histories of RayTether or a trajectory already running under those bounds.

## What happened to the cost of finding a blank?

If an attempt starts with a uniform register and only the free state is eligible, its chance is $1/M$. The expected number of immediately usable bound intervals per sampled register, counting rejected samples as zero, is $(M-1)/M$. Growing a one-shot ring cannot make that quantity diverge.

Continued operation pays the waiting time explicitly. Every initial register at a meeting visits the free state once per cycle. Uniform sampling of meetings finds that state with probability $1/M$. Uniform sampling in elapsed time finds it with probability $F/T$. For $M=1024,d=0.01$, these are about 0.098% and 21.66%. Arbitrary register initialisation here is at contact. This does not explain how to arrange the first encounter or provide the hardware.

During a bound block the earlier all-interval deficit estimate remains valid because filter error uses only the speed bound over the past and the current small spring extension. Each port loses at most $C$ of service over the whole block even if it starts empty. Before first filling, cumulative shortage is the largest positive prefix deficit less initial stock, clipped below at zero. After filling, every later interval deficit is at most capacity. Counting zero useful output throughout the free flight therefore gives the lower bound on long-run delivered power

$$L(B)=\frac{2(B-1)}{3(B+F)}.$$

An always-free detuned link delivers at most $1/2$ on average by the integrated incident bound in RayReserve. The certificate beats that ceiling exactly when $B>3F+4$. At $M=1024,d=0.01$ it guarantees at least 0.5220. With an extra per-state upkeep rate $c$, moving from $M$ to $M+1$ improves the **net lower bound** precisely when

$$c(B+F)(B+H+F)<\tfrac23 H(F+1).$$

This prices distinguishable states linearly by assumption. It does not establish the actual optimum or a heat cost.

## How fast can an empty store recover?

At the start of a bound block allow arbitrary stock. Use the reference response of RayTether. Its squared amplitude $W=1/(1+v^2/8)$ satisfies $0.27<W/3<0.28$. Over 32 time units the angular arc has length $A\ge32(v-1/128)$. Integrating the reference squared projection in angle gives at least $0.27A-0.28$ by the sine antiderivative. The actual energy arriving at **each** port is at least

$$\frac{0.27A-0.28}{v+1/128}-32/48>32q+C.$$

Consequently every store has filled at least once by then. They need not fill together. Each remains able to meet its demand until release by the interval bound. For $B>32$ all possible failures lie inside a window of length $G=F+32$ beginning at each free-flight start.

## Complementary phases

For two equal periods let $s$ be the offset between free-flight starts modulo $T$. If $G\le s\le T-G$, the risk windows have disjoint interiors. Service is therefore continuous after initialisation. With independent uniform time phases the probability of this sufficient condition is

$$\max(0,1-2G/T).$$

For $M=1024,d=0.01$ it is approximately 0.54474184. This is a lower bound. The two links need no prearranged offset in this sampling model. A different preparation gives a different probability. Start both at a meeting with independent uniform registers. The times to their next free flights are uniform on $0,H,\ldots,(M-1)H$. If their indices differ by $k$, the exact sufficient test is $G\le kH\le T-G$. Here $k\ge298$ and $k\le1008$. Each positive difference has $2(M-k)$ ordered realisations. This gives 527562 favourable pairs out of 1,048,576, about 50.31%. The reproduction script checks both sampling rules.

## Why rate drift matters

At the midpoint of each free flight the inputs are opposite. Within two time units of that midpoint their relative angular offset from opposition is at most $2d$. Under $d\le1/64$ and $\epsilon=1/128$, the useful vector has norm at most $d+\tau\epsilon<3\epsilon$ using the filter comparison. When two midpoints are less than one time unit apart there is a common three-unit interval of such low power. Even if all six stores start full and could pool energy, they have at most $6C+6(3\epsilon)^2<3(2/3)$ available. Continuous service is impossible. This covers identical offsets.

If $T_1/T_2$ is irrational, midpoint offsets modulo $T_2$ are dense. Indeed pigeonholing multiples of the ratio gives an arbitrarily small nonzero step modulo one in either direction. Repeating that step traverses the circle with arbitrarily small gaps, also from any later starting point. Thus there are arbitrarily late joint failures. For close periods with initial safety margin $a$ to either window boundary, a drift smaller than $a$ across the compared cycles preserves separation if both window lengths were included in the original margin. The model has no mechanism to correct unlimited drift.

## Verification

~~~sh
python3 -B check_ray_duty.py
file="$PWD/RayDuty.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

Ten Lean lemmas check selected energy, recovery, cost and window inequalities. The transport, renewal, timing and dense-orbit arguments are written. Python checks finite cycles and a numerical filter and store simulation with exact angular trajectories. For two equal cycles separated by half a period, both time steps show individual failures and no simultaneous misses over the tested overlap. The finer single-link delivered power is about 0.60518. The simulation starts with empty stores and filters. The indefinite result depends on the bounds above.

The load and recovery rules are dissipative. The registers can be reused reversibly. The result locates a benefit of coordination under redundancy and steady demand. It leaves rate matching between distinct links and endogenous adoption open.
