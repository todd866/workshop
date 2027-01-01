# When does retaining a collective phase help a population survive?

[Restoring mechanics](CLOCK_RAY_BRAID.md) · [Resource switch](CLOCK_RAY_BEAT.md) · [Lean](RayYield.lean) · [Exact checks](check_ray_yield.py) · [Index](README.md)

A group has to pay for access on two occasions. Its twelve primary rotors may all have different rates. Three rings share one of two collective phase relations through a common mechanical load. Both relations are stable in the reduced dynamics. One helps the group pay, the other hurts it.

**Choosing either relation with equal probability makes the group slightly worse at the first encounter. Keeping that same relation makes it better at passing both encounters when the internal phases are sampled afresh.** The change comes from which groups get to try again.

| Population | Pass the first test | Pass both tests |
|---|---:|---:|
| Independent phases | 17.676% | 3.124% |
| One shared sign chosen fairly and retained | 17.578% | 3.400% |
| Shared sign redrawn fairly at each encounter | 17.578% | 3.090% |

These are asymptotic sampling probabilities under the assumptions below. Both tests are compulsory. This differs from two chances to claim a single site in RayBeat.

## What the rotors supply

Take [RayBraid](CLOCK_RAY_BRAID.md) with four primary and four auxiliary rotors per ring. Each of the three rings has a signed sum of primary angles. In turns write

$$u=x_1-x_2+x_3-x_4\pmod 1.$$

The three terminal shafts share a slider. With the outgoing wave condition, one prepared ring can bring two undecided ones to the same collective phase. In the two basins the limits are $u=0$ and $u=1/2$, called plus and minus. The sign also recovers after a finite incident wave burst if the pre-burst transverse energy plus the incoming energy is below one in RayBraid units. That sufficient condition protects the sign. It does not guarantee immediate access during the disturbance.

We use the written convergence argument there. In particular the primary angles approach free rotation up to constant offsets, with the three alternating sums fixed. Assume no further integer relations among the twelve limiting primary rates. This holds generically under the projection argument there. It leaves nine independent phase directions.

A contact sampled uniformly from a long time interval therefore sees the product of three uniform measures on the constrained rings. For any nonconstant character of that product the frequency is nonzero, so its time average vanishes by integrating an exponential. Trigonometric approximation gives the same limit for continuous functions. The signs below have boundaries of measure zero because each individual phase is uniform. Bounding the time in shrinking neighbourhoods of those boundaries also removes the vanishing trajectory error. Each proper subset of a ring is uniform for either sign, since the omitted coordinate can enforce the constraint. This statement concerns primary phases. The end shafts can reveal the sign.

Take two independent draws of contact times in the same growing interval and order them. The event of passing both is symmetric, so its probability is the square of the one-draw probability conditional on the trajectory. Equivalently one may use separate successive long windows with independent sampling. Use the latter for the first-test and survivor fractions. No mixing of a quasiperiodic orbit is assumed. A fixed time lag need not work. The controls use independent uniform phases or fresh independent groups at each contact as specified in the table.

## How access is decided

Number the rings cyclically. Read each rotor as a sign according to its half-circle. At each ring take its first pair of signs and add the next ring's first sign to make one bank of three. Take its last pair and add the next ring's third sign to make the other bank. Each ring controls one [RayBeat board](CLOCK_RAY_BEAT.md) after the fixed layout shifts. At each of the nine positions the selector is the XOR of its row and column bits. If the first side has $k$ active selectors the other has $9-k$.

Each side has a preview load $387<L<388$ and spends 3.5 units per active selector. At least one can pay 386 precisely when $k=0$ or $9$. Thus each bank must be internally unanimous. The two banks can disagree. Any one of the three boards suffices to release the group. No test reads the sign of $u$ or rewards copying.

The board connections, loads, threshold and release rule are supplied. The contacts are ideal passive readings with separately funded loads. They neither reset the rotors nor change their motion. There is no accounting here for building the boards, driving the loads or maintaining quiet incident channels. For a single test against a rival with a fair tie draw, the difference of expected site shares is the difference in qualification probabilities because the joint event cancels. The repeated survival calculation assumes access whenever qualified, without rival exclusion.

## A four-way relationship controls the cost

Write $s(x)$ for the half-circle sign and $d=x_1-x_2$ modulo one. Conditional on $d$, the two pairs have independent uniform origins with differences $d$ and $u-d$. The expected product of the two signs of a pair of difference $d$ is

$$A(d)=1-4\,\mathrm{dist}(d,\mathbb Z).$$

The product is negative for twice the circular distance as a fraction of starting positions. Let $r$ be the mean product of all four signs. For $u=0$ this is the mean of $A(d)^2$, hence $\int_0^1(1-2x)^2\,dx=1/3$. For $u=1/2$ the second factor changes sign, giving $-1/3$. Independent phases give zero. The same zero arises for $u=1/4$ since shifting the correlation by half a turn negates it and reflection preserves it.

Let a ring be ready when both its own pairs agree internally. Its probability is $p=(1+r)/4$ by multiplying the two pair indicators. Its address consists of its first and third signs. These four addresses are equiprobable and independent of readiness. Shifting both members of either pair by half a turn preserves the constraint and readiness while toggling just one address bit.

Board $i$ opens when ring $i$ is ready and its address matches the next ring's. One board opens with probability $p/4$. Three boards share inputs. Of the 64 equally likely address triples, 24 have no matching edge, 36 have exactly one and four have all three. Conditional on the addresses the three readiness events are independent. Thus group access is

$$F(p)=\frac{36p+4[1-(1-p)^3]}{64}=\frac{12p-3p^2+p^3}{16}.$$

| Ring law | One board | Any board |
|---|---:|---:|
| Plus | $1/12$ | $25/108$ |
| Independent | $1/16$ | $181/1024$ |
| Minus | $1/24$ | $415/3456$ |

The single-board gain and loss cancel in a fair mixture. The three-board gain and loss do not. If each ring instead chooses an independent fair sign, its sign vector is uniform on all sixteen possibilities because the two conditional laws have identical proper marginals and opposite fourth moments. The independent-phase baseline then applies to a single encounter. A fixed favourable orientation is also contingent on the wiring. Complementing the second input of every ring before routing exchanges the two outcomes.

## What selection retains

Write $H(r)=F((1+r)/4)$ and $b=H(0)$. Averaging a common positive or negative fourth moment with equal weights gives two exact identities.

$$\frac{H(r)+H(-r)}2-b=-\frac{9r^2}{1024},$$

$$\frac{H(r)^2+H(-r)^2}2-b^2=
\frac{r^2(25983+423r^2+r^4)}{1048576}.$$

The signs oppose each other for every nonzero $|r|\le1$ under the same address and sampling assumptions. At $r=1/3$ the first penalty is $1/1024$. The two-test probabilities are $812225/23887872$ with retention and $32761/1048576$ without collective phase structure. Redrawing the common sign independently each time instead gives $(b-1/1024)^2$.

A plus fraction above $1567/3080$ beats the independent baseline on a single test. From an initially fair mixture the plus fraction among survivors is $160/243$. This is ordinary conditioning by differential survival. With a fresh draw, all proper primary phase marginals within a ring remain unchanged even as the winning sign becomes more common. This does not describe the distribution at the instant of successful contact, which is biased by that event.

For a direct control on independence, let the second contact repeat the first sign record exactly with probability $1-f$ and use an independent time with probability $f$, in both populations. The retained group passes both more often precisely when

$$f>\frac{746496}{2854927}\simeq0.26148.$$

This mixture is an explicit sampling model. It gives no universal threshold for a lag or for temporal correlations. If contact times never change the internal reading, the single-test deficit remains.

## Limits and checks

The three-ring mechanical model supplies attraction of a relation in a subsystem. Reversal of the full waves can undo it. The contest uses the same primary angles, but the successful contacts do not feed power back into the mechanical load. Differential survival among prepared groups does not establish reproduction, evolution of the wiring or emergence of physical time. There is no density-independent claim that a larger population wins. The favourable single-test advantage would be exhausted by an extra cost of $1513/27648$ in units of one qualification reward.

[Lean](RayYield.lean) checks 19 results including the integral, address counts, probability algebra, survivor update, two-test gain and sampling threshold. The mechanical limit, equidistribution and reduction to the probability law are written arguments. [Python](check_ray_yield.py) independently computes each sign-cell weight by slicing a four-dimensional unit cube, checks all triples and evaluates the nine XOR entries of each board on all 4,096 joint sign records per law. For the cube calculation, reflecting the two negative interior coordinates gives a sum of four uniform variables. Inclusion-exclusion for the volume below a sum, followed by differentiation, gives the cubic density in the script. The factor $1/8$ is the cell probability $1/16$ times the change of scale by two.

From this directory with the Workshop Mathlib environment available, run

~~~sh
python3 -B check_ray_yield.py
file="$PWD/RayYield.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~
