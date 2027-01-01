# Can local oscillators grow a common count without a random scheduler?

[Lean lemmas](KitDrive.lean) · [Exact replay and state checks](kit_drive.py)

Four sites run at different speeds. An opportunity occurs when a local rotor crosses a mark while its shutter is open. The sites receive no common tick, trajectory, leader, random draws or score for synchrony. They can use surplus from work to copy their local rules into vacant links.

**One fixed drive gives a working common count from 15 of 27 relative phase arrangements. With copying errors switched off, the identical drive loses every link from all 27.** Initially no site knows how to wait. A copying error can create a waiting gate. Later, faithful copying can spread it. The endpoints of every surviving link keep exchanging the lead.

**The way offspring inherit roles changes the outcome.** In this four-site example, pooling the earnings of the two sellers selects the ability to make copying errors in both roles. Preserving their roles selects a division of labour. It sustains the same 15 clocks and leaves the sellers with 18.25% more surplus. Both comparisons use earnings alone.

For paths of arbitrary finite length, under sufficient conditions on the local frequencies, **one protected pair recruits the whole path**. With independent initial settings the probability of forming such a pair tends to one as path length grows in a specified family. The lower bound is very conservative.

A common count here means each site's number of accepted moves stays within a fixed difference of its neighbours' counts while all advance without bound. It does not mean equal instantaneous phase. We assume continuous motion, a direction for reading crossings and ongoing power. This derives a shared count from different local rhythms. It leaves the origin of physical time open.

## Local rules

Use a path of $n\ge4$ sites. Each site has a ternary phase and three independent drives in turns, advancing uniformly modulo one. Their periods are $P_i$ for a motor, $S_i$ for a shutter and $D_i$ for a price dial. The phase translations invert by subtraction. At a motor crossing of zero, offer a move if the shutter is in $[0,1/2)$. Assume no simultaneous motor crossings. The mathematical parameter orders the crossings. Sites read only their own phases and incident slots. A common increasing reparametrisation of the same trajectories preserves the event record.

Each slot linking neighbours starts occupied, with an eager gate E at each end. A waiting gate Y can refuse a proposed move. Any veto cancels the entire offer without payment. Otherwise the site advances its ternary phase by one, even if some jobs fail. Each previously occupied incident slot independently receives a fresh 32-unit packet, divided between two ports as $16(1\pm\cos\Delta)$ using the pre-move phase difference in radians. These are the two squared outputs of a lossless sum and difference mixer supplied with equal inputs. The split is either $(32,0)$ on a tie or $(8,24)$ otherwise.

* **Service.** The sum port pays 12 plus one per Y gate. Its store holds six and starts full. Refill to capacity and let any excess leave unless used in a sale. A high leaves 12 to 20 spare. A low leaves at most two, so consecutive lows cannot both be paid.
* **Separate jobs.** A slot has coprime integer loads $0<k<q$. The difference packet on a low is worth $q$ local quanta. On the first successful low, put $q-1$ at the moving end and zero opposite. From then on left owes $k$ per left move and right owes $q-k$ per right move. Add any difference packet to the moving end, pay its job, cap that end at $q-1$ and export excess. No borrowing from the other end.
* **Veto or loss.** Y waits when one ternary step ahead on that edge, or when tied and unable to pay its active job. E attempts regardless. A shortfall on an accepted move empties that slot. A vacancy has no veto or service obligation. The underlying site phases keep moving.
* **Sale.** If the mover had one vacant slot and earns a high on the other, the surplus may buy into the old vacancy. Read the mover's dial quadrant in increasing order. The prices are 21, 12, 12 and 20. Buy whenever affordable. Copy the donor gate at the moving end into both ends of the vacancy, flipping only the remote copy in the third quadrant. The price covers equipment and a full new store, with no private jobs active until the first low. All sales preserve site phases. In the control omit the flip and keep the price.

The price-20 sector exposes an individual cost. A full EE donor at a cold tie can sell. Substituting Y at the moving end leaves only 19. Its local competitor can make a sale it misses. This is a particular comparison, not a universal disadvantage. All E initially, together with faithful copying alone, makes any Y impossible.

## A seed in five offers

Write the four consecutive sites as $l,w,v,u$. In ternary phases relative to $v$, start at $(0,1,0,0)$. The two outside sites stay shut and the inner sites offer in order $w,w,w,v,w$. Keep $w$ in the second price quadrant and $v$ in the third.

| Offer | What changes |
|---|---|
| First two at $w$ | Both adjacent slots receive two lows and fail. |
| Third at $w$ | It advances without contacts to phase one. |
| First at $v$ | Its high with $u$ buys the empty link to $w$. The remote copy at $w$ becomes Y. The new endpoints are tied. |
| Fourth at $w$ | The new Y can lead on the cold tie. Its high pays for a faithful YY copy into $lw$. |

Only a firing endpoint writes a slot. Outside proposals cannot change this evidence while the guards stay shut. Each YY link is permanent on a path. From a mismatch only the lagging end can move. It receives a low with a full base store and enough job credit. From a tie a high restores the base store before the next low. At a funded tie with accounts $(x,q-1-x)$ exactly one end can lead, the left if $x\ge k$, the right otherwise. At the next tie the left account is $x-k\bmod q$. Neither end can monopolise the lead. The rule is a reversible rotation of a balance that actually pays for work.

Here is a positive-volume source of the five offers. Choose each motor period independently from either $[1,1.05]$ or $[4,4.2]$ with equal probabilities and continuous densities within each band. Start all drive angles and ternary phases independently and uniformly. Assume shutter and price periods exceed 128. Require $w$ fast and $v$ slow. With first crossing delays $zP_w,u'P_v$, take $0<z<1/3$ and $5/8<u'<11/16$. The third fast crossing is earlier than the first slow crossing by more than $1/20$, and the fourth is later by more than $9/80$. All five occur before $7/2$.

Leave the last $1/32$ turn of each selected sector unused at launch to accommodate drift. Four shutter restrictions, two price sectors and the relative ternary phases then give the sufficient-event probability

$$
 p=\frac14\frac13\frac1{16}\left(\frac{15}{32}\right)^4
     \left(\frac7{32}\right)^2\frac1{27}
   =\frac{30625}{68719476736}.
$$

Disjoint four-site blocks use independent launch variables. Given the recruitment conditions below, takeover has probability at least $1-(1-p)^{\lfloor n/4\rfloor}$. This only counts one special way of getting a seed. The four-site example below uses a particular drive rather than this distribution.

## Why a single pair can spread

The argument uses intervals of local activity. A sweep is any interval in which each required site receives at least one opportunity. It is a unit for a proof. Sites do not wait for a sweep boundary.

**Progress.** On an occupied path at most one end can veto on any single edge. If every vertex were blocked, the left endpoint would point right, forcing its neighbour to point right, all the way to the last endpoint. Impossible. Some move is available. While all sites in this component get offers, at least one must act per sweep if its state would otherwise remain fixed.

**Discrepancy.** Over any stretch where a link survives, endpoint move counts differ by at most three. Represent the right-minus-left phase gap by $-1,0,1$. Until a wrap, its change is the difference of the move counts, of magnitude at most two. A wrap requires the already ahead site to move on a low. It leaves unequal phases and depleted base stock, so the next use necessarily fails. That last wrap can add one. On YY it is forbidden. Bounds add along paths of surviving links.

**Clearance.** Suppress sales by keeping all prices at 21. Hold one site $v$ shut and all others open. Consider an incident slot whose opposite end is E. If this edge survives, the occupied branch on that side cannot wait on $v$ because E never vetoes. Each sweep gives at least one accepted move in the still-connected branch. Other links can break. Count moves at each site only through its disconnection from $v$. Before that last move the intervening path survives, giving at most $3n$ moves at that site relative to $v$, plus at most one breaking move. More than $n(3n+1)$ sweeps contradict this bound. Thus every such slot empties. Give each vertex such a hold once during the expensive interval. Only YY and vacancies remain. The order of holds is immaterial.

**Expansion.** Let $Q=\max q_i$. With every site active and all prices 12 and faithful, a boundary YY next to a vacancy must supply a sale. If no sale occurs, take its connected component. Every sweep yields an accepted move there. The boundary mover gets a high within $Q+2$ of its own moves, allowing cold start and a partial pair. Indeed the first low begins service and rotation visits every residue within $q$ exchanges. While waiting, every component member can have made at most $Q+2+3n$ moves. So $n(Q+2+3n)+1$ sweeps suffice for some birth. Every birth is YY. At most $n$ such gains suffice. With no seed left after clearance, vacancies are absorbing.

On the resulting full path every site continues. At least one site must make arbitrarily many moves by the progress argument, and the YY discrepancy bound brings every neighbour along. The sites can use their own moves to index work. Counting increments **from takeover**, adjacent counts differ by at most two. Their earlier histories can have much larger offsets. Behind that count, the successive matched layers of a path can visit $\prod_i q_i$ distinct joint balances for pairwise coprime loads. Lift the signed gaps along the path to integer heights. Each link sees one advance at each end between consecutive matched height levels, in its funded order. Layers can overlap physically. Since the rotation at each return is independent of the interleaving, the joint period is the least common multiple of the $q_i$. This counts private dynamical states. It does not give a positive entropy rate. If both phases remained equal at every service after jobs began, the difference port would always be empty and finite stocks could not cover ongoing separate jobs.

## Where the opportunities come from

Here is a sufficient family, with deliberate separation of local time scales. No global phase counter is read by any site. Write $L=n[n(Q+2+3n)+1]$. Either the clearance of one held site or expansion from a seed fits in $L$ sweeps. A length-six interval with specified shutters fixed provides one sweep since $P_i\le4.2$.

1. Take all $S_i$ in $(64L,96L)$. Require the shutter phase vector to visit each of the following open boxes in a uniformly bounded duration $H$, from any initial phases. Put each required open shutter in $(0,1/4)$ and each shut one in $(1/2,3/4)$. Use one box per single shut site and one for all open. Each hit gives more than $6L$ of the required setting.
2. Put $B=H+6L$ and choose price periods in $(64B,80B)$. Require the price vector to return to $(1/16,1/8)^n$ from every initial phase. Following such a return all prices stay at 21 for at least $8B$. Every required hold fits inside the first $B$, even allowing the searches to proceed concurrently. Each individual dial then crosses into the cheap faithful quadrant by $15B$ and stays there until after $24B$. During the staggered transition all possible sales are faithful from YY. A full expansion interval fits inside the common cheap period.
3. These events recur. This proves eventual resolution from any reachable state and continued progress on a full path. A seed created before an expensive episode cannot disappear. This argument assumes that fresh packets continue arriving no matter how long the search takes.

**A finite frequency condition.** For either bank of rotors let $f$ be its vector of frequencies in turns per unit parameter. For one required box choose a centred sub-box of radius $h<1/2$ in every circle coordinate. On deviations $x$ from its centre, use

$$
 P(x)=\prod_{i=1}^n\cos^{2m}(\pi x_i),\qquad
 \mu=\left[4^{-m}\binom{2m}{m}\right]^n,\qquad
 b=\cos^{2m}(\pi h).
$$

Outside the box $P\le b$. Choose $m$ so $\mu>b$, possible since the central binomial probability is at least $1/(2m+1)$. Expanding the finite product in exponentials gives constant coefficient $\mu$ and nonnegative coefficients summing to one, all with integer indices of magnitude at most $m$ per coordinate. Require

$$
 \Delta=\min_{0<\|k\|_\infty\le m}|k\cdot f|>0 .
$$

Each nonconstant term along $x+tf$ averages over length $H$ to magnitude at most $1/(\pi H\Delta)$ by direct integration. Thus $H>1/[\pi\Delta(\mu-b)]$ guarantees a hit uniformly over starting angles. Use the largest bound for the finite family of boxes. This excludes only finitely many resonance planes within each bank. Independent continuous frequencies avoid them almost surely. It also permits commensurate examples with sufficiently large denominators. No special prime frequencies or infinite random tape are required. The bound may be extraordinarily long, and the period ranges were chosen for this proof, not selected by the sites.

For fixed periods, the drive has zero asymptotic information rate in the following counting sense. Over duration $T$, each site has $O(1+T)$ candidate crossings. Ordering them, deciding the endpoint cut and testing local sectors uses $O((1+T)^2)$ affine comparisons in the $3n$ starting delays and angles. Each sector test has only a bounded number of relevant integer translates per crossing. In fixed dimension $d$, $M$ hyperplanes make at most $\sum_{j=0}^d\binom{M}{j}$ open regions by induction, since the last plane splits at most as many regions as its induced arrangement. Away from ties only polynomially many distinct words occur. For fixed $n$ their log count divided by $T$ tends to zero.

## A small drive with much shorter periods

The following example is a separate finite calculation and does not require the scale separation above. The loads from left to right are $(2,1),(3,1),(5,2)$. Periods and delays are in fixed model units. Angles are in turns.

| Site | Motor period | First delay | Shutter period | Shutter angle | Price period | Price angle |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 4.17 | 3.901 | 97 | 0.95 | 293 | 0.375 |
| 1 | 1.01 | 0.202 | 91 | 0.20 | 311 | 0.375 |
| 2 | 4.10 | 2.703 | 101 | 0.125 | 337 | 0.525 |
| 3 | 4.07 | 1.104 | 107 | 0.90 | 347 | 0.375 |

The [checker](kit_drive.py) encloses all 1,084 motor crossings through 630.0035. Vary all 24 entries independently by up to $10^{-7}$ in the stated units. Crossing intervals remain disjoint and each shutter and price band stays fixed. The resulting 548 offers resolve all **60,944** states reachable from eager starts under arbitrary offers and sectors. The two terminal classes are closed. Starting from 27 distinct relative ternary arrangements with these settings gives 15 working paths and 12 extinctions. Keeping all 548 offers and replacing the remote flip by faithful copying gives 27 extinctions.

For the central parameters and start $(0,1,0,0)$, takeover occurs at 297.903. By the time every site has made at least twelve further moves, the four increments are $(13,13,12,12)$ and both ends have led on every link. The initial settings are selected examples. The 15/27 fraction averages only over the 27 phase arrangements.

For nearby periods where all twelve frequencies are rationally independent, the same word must recur from arbitrary drive phases. Apply the finite frequency argument to the joint set of initial-angle windows producing the certified word. First delays are equivalent to motor angles locally. The eventual outcome can depend on the history before that occurrence. This extension gives eventual resolution, not a 15/27 law for arbitrary launch angles.

## What does selection keep?

Only sites 1 and 2 can sell, since a sale needs both a donor and an empty slot. Give each seller a heritable rule. F always copies faithfully. A allows the remote flip in the third price quadrant. The rule is separate from the gates being copied. Credit each firing site with the surplus of all its successful highs, after actual purchases. Sum until the same physical cut at 630.0035, including the output of groups that later fail. No payment depends on the final state.

| Site 1, site 2 | Site 1 surplus | Site 2 surplus | Both sellers | All four sites | Working launches |
|---|---:|---:|---:|---:|---:|
| F, F | 836 | 144 | 980 | 1,000 | 0/27 |
| A, F | 836 | 144 | 980 | 1,000 | 0/27 |
| F, A | 4,384 | 1,518 | 5,902 | 7,980 | 15/27 |
| A, A | 3,568 | 1,423 | 4,991 | 7,110 | 15/27 |

These are totals over the same 27 equally weighted launches. The successful arrangements are identical in the last two rows. Allowing the flip in role 2 rescues the system. With that rule in place, enabling it in role 1 reduces **both** sellers' earnings. The effect is conditional on their different motor settings and loads. It does not establish that one position has a universal advantage.

Both inheritance calculations use deterministic expected returns, as in an infinite population. A finite population can lose a rule through sampling. Only the two interior roles reproduce here.

**Pooled inheritance.** Draw the two seller rules independently with A frequency $p$. Let each unit of retained seller surplus have equal weight in the parent pool, with faithful inheritance of the parental rule. Fresh groups receive the same drive settings, new independent uniform ternary phases and no inherited gate state. Under this idealised reproduction law the mean pair total in table units is

$$
 D=980(1-p)^2+(5902+980)p(1-p)+4991p^2 .
$$

The A contribution is $(1518+836)p(1-p)+4991p^2$. Subtract $pD$ and split the change into the covariance of pair composition with total returns and the average within-pair contribution. This is the two-level Price identity, here in units of total pair surplus.

$$
 \boxed{D(p'-p)=
 \underbrace{p(1-p)(2461-911p)}_{\rm between}
 -\underbrace{1087p(1-p)}_{\rm within\ loss}
 =p(1-p)(1374-911p).}
$$

The signed within term is $p(1-p)[(1518-4384)+(836-144)]/2$. A's disadvantage in the first mixed orientation outweighs its advantage in the other. This is a negative average within-group covariance. It does not say that switching to A hurts the same individual in both roles. For $0<p<1$ the net change is positive. Each generation's F to A odds are at most $4528/4991$ times the preceding odds, by the ratio of their expected earnings. Consequently $p\to1$. The working fraction per fresh generation is $15p/27$.

**Role inheritance.** Instead, draw independently from two parental pools with A frequencies $x$ at site 1 and $y$ at site 2. Each pool receives only its own role's earnings. For interior starting frequencies,

$$
 \frac{y'}{1-y'}=\frac{y}{1-y}\frac{1518(1-x)+1423x}{144},\qquad
 \frac{x'}{1-x'}=\frac{x}{1-x}\frac{836(1-y)+3568y}{836(1-y)+4384y}.
$$

The first multiplier is at least $1423/144$. Since $y$ increases, the second is bounded above by $1-816y_0/4384<1$. Thus $y\to1$ and $x\to0$. The working fraction $15y/27$ has the same limit as under pooling. The division of labour leaves the sellers $911/4991$ more surplus relative to the pooled limit. With no A in the second pool initially there is no source for it there. If the first pool starts entirely A it cannot regain F under faithful inheritance.

**Changing the observation window.** The 548-offer cut was chosen after finding the resolving word. The checker also tests every prefix from offer 104 through 900. At all 797 cuts the within term is negative, pooled A is favoured at all interior frequencies, and role inheritance favours F at site 1 when $y>0$ and A at site 2. For each table the pooled numerator after dividing by $p(1-p)$ is affine, so both endpoint signs suffice. Some signs fail earlier. Independent rational enclosures preserve these 900 offers through 1021.3125 under the same parameter tolerance. The sweep varies the cut within one drive, not the population of environments. The grouping, conversion of surplus to reproductive weight and repetition of the environment are assumptions. No endpoint earns a parental role in this calculation.

## Checks and limitations

Run `python3 -B kit_drive.py` with Python 3.10 or later. It uses exact fractions, integers and finite sets. It tests 81 seed replays, 4,368 individual slot states for reduced loads through denominator 12, and 975,104 full-path transitions. A separate search takes all orders and repeats up to the first complete sweep. In the four-site graph, holds at sites 0 through 3 need at most 13, 9, 8 and 14 such sweeps respectively. From all 732 partially protected states with only vacancies and YY, 13 clean sweeps suffice. The optional cross-check requires the earlier payment module alongside the script.

Run `lake env lean -DwarningAsError=true /path/to/KitDrive.lean` in a Lean 4.36.0 project with mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The 26 Lean lemmas cover the restricted five-offer replay, timing and price inequalities, signed discrepancy under the stated transition conditions, path progress, counting bounds, conditional resolution, the scalar frequency estimate, selection identities, earnings ratios and decay of odds. The complete graph and the earnings table use Python. The physical reduction to the lemmas, Fourier expansion, interval construction and interpretation of the population accounts are written proofs.

The launch distribution, local power, path, sensing and market rules are inputs. Lossless mixing and invertible phase translations do not make copying and depletion reversible on the retained state. In a reversible dilation an incoming blank packet can exchange with a spent packet carrying the old state and the result. That construction needs somewhere to put the displaced information. This example does not explain the preparation of fresh packets, the origin of temporal direction, or why evolution would select these precise rules.
