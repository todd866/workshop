# Can unused energy organise a shared transmission event without protected wiring?

[Earlier port model](CLOCK_RAY_PORT.md) · [Receiver](CLOCK_RAY_DETOUR.md) · [Oscillator law](CLOCK_RAY_POLAR.md) · [Lean](RayFlux.lean) · [Exact checks](check_ray_flux.py) · [Index](README.md)

**A signal that interferes with transmission can pay for the next rearrangement.** In this model the mixer sends energy to two destinations. One powers a collective launch. The other gives the group producing it another chance to change. Routing the second output locally can sustain a population where pooling it cannot, with the same total input and the same receiver.

No changing triple is protected, and no output is designated as the trigger. Even a founder whose every triple is initially in conflict can establish a lineage. The fully local walk on wirings satisfies detailed balance before transmission and losses. The shared opportunity to transmit appears when many local processes jointly have enough useful power.

| Mutable triples | Fraction routed locally | Live first clear return from a clear start | Population at low density |
|---|---|---|---|
| 9 | 0 to 75% | At most 0.598136 even with unlimited contacts | Dies out almost surely |
| 9 | 90 to 100% | Above 0.617 within 320 contacts | Positive probability of survival |
| 10 | 0 to 100% | At most 0.603998 even with unlimited contacts | Dies out almost surely |

These are sufficient bounds at 99% memory survival per contact. The intermediate range for nine remains open. The ten-triple result concerns this family of routers and loads.

## Changing the mechanism

Keep the [32 labelled phase relationships](CLOCK_RAY_HOLD.md) and exact rate grid $r_i=4+(i+p_i-2)/31$. Each row chooses a Walsh combination of 32 phase differences. Partition the first $3m$ rows into consecutive triples, $m=9$ or $10$. Each triple permutes its own columns. Remaining rows are fixed identity connections. All triples can change, including any performing a useful role. In contrast to RayPort, there is no protected selector triple. Fixed background rows and the universal receiver are still supplied.

In each triple a permutation gives either no equal pairs of rates, a single equal pair, or three equal pairs. Call these states E, S and T. E consists of the three even permutations. Swapping a uniform pair takes any E to S with probability $2/3$ and T with probability $1/3$. Every swap from S or T restores E. A packet is clear exactly when every triple is E, by the [end-of-packet receiver](CLOCK_RAY_DETOUR.md). The dynamics never query this classification.

Give each triple a lossless three-port mixer and $9/m$ units of pilot energy, divided equally among its inputs. Use the phase advances, triangular intensity envelope and local duration $T_0=279$ of RayPort. In units of $3/m$, energy reaching its common output is

$$q=1+\frac23\sum_{i<j}\operatorname{sinc}^2((r_i-r_j)T_0),\qquad \operatorname{sinc}(x)=\sin(x)/x.$$

Here $\operatorname{sinc}(0)=1$. Each unequal pair contributes at most $1/81$ inside the sum. Allow up to 0.001 absolute error in $q$, with the complementary output taking the balance and physical $q\le3$. The following enclosing intervals suffice.

| State | Lower $q$ | Upper $q$ |
|---|---:|---:|
| E | 0.999 | 1.026 |
| S | 1.665 | 1.685 |
| T | 2.999 | 3.001 |

### Which group changes next?

Let $Q=\sum_b q_b$. A fraction $\lambda$ of each common output drives that triple's next swap opportunity. Divide the remainder equally. Choose the next active triple in proportion to its share

$$p_b=\lambda q_b/Q+(1-\lambda)/m.$$

For example, independent exponential waiting times with rates proportional to those shares implement this draw by first arrival. Choose the swapped pair uniformly. This stochastic response to flux is a premise. The periods of the oscillators need not agree. The first move uses a fresh initial pilot, with launch disabled until after at least one change. An unspent launch allocation expires at the end of each contact.

### When can the population transmit?

After each swap and settling, acquire a fresh pilot. The other mixer outputs deliver $9-3Q/m$ to a common store. Two fresh [loads](CLOCK_RAY_SORT.md) each supply $S_0=14560/31$, with useful part $F=\sum_i r_i^2/2$. Divert the same fraction $11/250$ from every useful output in both loads. This adds $P=11F/125$ to the store. The parent launches once, as soon as

$$P+9-3Q/m\ge B,\qquad 41.53\le B\le41.58.$$

The identity maximises $F$ at $S_0-64$. On a clear wiring each nonidentity triple loses another $3/31^2$. Hence $P<35.7$ always and $P>35.69$ when clear. In the clear case $Q/m\le1.026$. A single bad triple already forces $Q/m\ge0.999+0.666/10=1.0656$. Substitution gives exactly the first clear return as the launch event. No separate conflict bit is supplied to the sender.

Memory survives each contact independently with probability $s=0.99$. Two fresh independent sites have uniform barriers on $[0,S_0]$. Each bid gets the remaining $239F/250$. A child inherits the transmitted wiring and starts with its own phases in the specified capture regime. The router is common infrastructure within a population. The conditional mean number of children at a launch is between 1.651 and 1.652. A 320-contact parent has at most $9+320(9+2S_0)$ allocated pilot and load energy. The cost of building, powering and resetting the rest of the apparatus is outside this allocation. Waiting times themselves carry no extra attrition.

## Certifying the return probabilities

Ignore attrition in the walk and let $\tau$ be the first positive clear visit. The probability of a live launch by contact $H$ is $f_H=\mathbb E[s^\tau\mathbf1_{\tau\le H}]$. For a state with $i$ single ties, $j$ triple ties and $k=m-i-j$ clear triples, take a candidate table $V(i,j)$ in millionths with $V(0,0)=10^6$. In a nonterminal state the three continuation values, multiplied by three, are

$$a=2V(i+1,j)+V(i,j+1),\qquad b=3V(i-1,j),\qquad c=3V(i,j-1).$$

Missing states have zero weight. Let $x,y,z$ be the current mean common energies of the three classes, in thousandths. Put $L=kx+iy+jz$ and $r=100\lambda$. The discounted next value is

$$D=\frac{99}{30000}\left[r\frac{kxa+iyb+jzc}{L}+(100-r)\frac{ka+ib+jc}{m}\right].$$

A lower certificate has $V\le D$ everywhere off the terminal state. An upper certificate reverses the inequality. After multiplying by $mL>0$ the difference is affine separately in $x,y,z,r$, so all 16 corners suffice. This works even if exact energy values depend on the wiring or previous observations within the envelopes. The two counts need not themselves define a Markov chain.

Iterate the inequalities until return or step $n$. The remaining contribution from paths still outside is bounded by $s^n$ in probability units. Taking $n$ to infinity bounds $f_\infty$. From clear, the first mandatory step contributes $99(2V(1,0)+V(0,1))/(300\cdot10^6)$. The lower certificate gives 0.63319212. The upper certificates give 0.59813523 and 0.60399702. At $H=320$,

$$f_\infty\le f_H+s^{320}(1-f_H)<f_H+0.041(1-f_H)$$

whenever $f_H<1$. This proves the table. For nine with at least 90% local routing, every entry of the lower table is at least 463000. Thus even from any initially blocked wiring $f_{320}>0.44$.

## From one disordered founder to a population

For either upper certificate the expected number of children per clear parent is below $0.605\cdot1.652<1$. The first moment forces extinction from finite starts, since every successful child starts clear. For strong local routing at nine, a clear parent instead has mean above $0.617\cdot1.651>1.01$.

More directly, with independent fresh opportunities let $h=1.651/2$. If each child has at least probability $u$ of reaching a given generation then its clear parent has at least $0.617[1-(1-hu)^2]$ probability of reaching one further generation. At $u=0.04$ this exceeds $u$. Induction from generation zero and continuity of decreasing events give at least 4% survival probability. Replacing the first factor by 0.44 for a blocked founder gives **more than 2.8% survival probability from any starting wiring**. This is an open habitat with an ongoing supply of opportunities.

For a finite variant start with one founder in 20,000 sites, with at most 100 rival sites occupied throughout. Retire one parent before each pair of bids and draw sites uniformly with replacement, updating occupancy after each bid. Before reaching 100 matching individuals, each bid finds an available site with probability at least 99%. Count matching by router type, allowing wiring changes. Process parents without advance knowledge of their draws. The comparison branching process with $h$ replaced by $0.99h$ and $u=0.01$ still satisfies the induction. Its probability to survive from any wiring exceeds 0.7%. Couple until the real population hits zero or 100. The latter stopping time is almost surely finite since 100 consecutive first-contact losses would empty any smaller population. Hence the chance to **reach 100** exceeds 0.7%. This gives no guarantee of indefinite finite-population survival.

## Why a reversible walk can still preserve diversity

For this section use full local routing, repeatable positive energies depending only on each triple's wiring, and the unconstrained walk without deaths and launches. At wiring $x$ a reversible weight is

$$\pi(x)=Q(x)\prod_b q_b(x_b)^{-1}.$$

Along an edge changing only triple $b$, multiplication by $q_b(x_b)/(3Q(x))$ gives $\tfrac13\prod_{d\ne b}q_d(x_d)^{-1}$ in either direction. This is stochastic detailed balance. It does not make the energy supplies, losses or births reversible.

Start uniformly over the $3^9$ clear wirings. The kernel $K(x,y)$ of a first positive clear return to $y$ by 320, weighted by survival, satisfies the same balance on clear states. Reverse each path. Its interior still contains no clear state and the factor $s^n$ is unchanged. On clear states the ratio of largest to smallest weight is at most $(1.026/0.999)^9$ by expanding $Q$ in the product. Thus each column sum of $K$ is bounded by this ratio times a row sum, hence by the ratio.

Condition on a particular bid succeeding in the uncrowded model. The largest probability of any transmitted wiring is bounded by

$$\frac{(1026/999)^9}{3^9}\frac{1.652}{1.651\cdot0.617}<2^{-13}.$$

This is more than 13 bits of conditional min-entropy in a successful handoff. Each clear triple has only two unordered spectra. Even given the entire unordered spectrum, the **average** best guessing probability is below $2^9/2^{13}=1/16$, by summing the maximum joint probability for each spectrum. This is retained diversity from a specified prior. It is neither generation of that many bits from a single founder nor a bound for indefinitely many generations.

## What remains supplied

Local feedback and pooling compete here as alternative architectures. Their routing fractions are given. The result does not explain how a population constructs a router, evolves its fraction, acquires its first pulse reference or grows a receiver. There is a common energy store and an assumed local event order. The timing of a successful collective event follows from the power flows, without deriving physical time or a universal period.

## Reproduction and scope

From this directory with the Workshop mathlib environment available, run

~~~sh
python3 -B check_ray_flux.py
file="$PWD/RayFlux.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

Python constructs integer bounds by rounded iteration and compares them with the embedded tables. Lean independently checks all 2,768 corner inequalities using kernel computation, plus scalar estimates, the balance identity and numerical probability margins. The 15 Lean statements do not formalise the integral reduction, stochastic comparison, stopping argument or path reversal. Those are written proofs.
