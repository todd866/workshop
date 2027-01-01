# Can a memory rule spread from one site while making shared clocks rarer?

[Lean](KitVacancy.lean) · [Policy and certificate checker](kit_vacancy.py) · [Visit solver](kit_vacancy_visits.cpp) · [Ring checks](kit_vacancy_ring.py) · [Earlier one-decision model](KIT_TRIT.md)

**Yes, by a very small margin in this example.** A site pays for a three-state memory. The site loses on its own contribution while its neighbours gain. Starting from one copy in a ring, the rule is more likely than a neutral variant to take over for every population size from 11 upwards. The chance of a shared clock in a triangle drops by about 18 parts per billion when the rule takes over. Direct imitation across an edge reverses the selection result.

The number 11 depends on a price chosen after calculating the returns. At 11 sites the excess probability of takeover is only about $6.8\times10^{-12}$ above $1/11$. This is a sign result for a specified model. It gives no evidence of fast or reliable spread in nature.

## Repeated decisions and a stronger control

Keep the [paid contacts, phase pulses and scout](KIT_TRIT.md#where-the-record-comes-from) with loads $(2,1),(3,1),(5,2)$, all eager gates and nine equiprobable relative phase starts. Each offer chooses one site uniformly. Supply ends independently after each offer with probability $1/64$. Share the residual output equally. The clock event here is a working protected tree at the start of the final offer. The [tree argument](KIT_TREE.md) bounds relative move counts while work continues. There is no payment for this event.

Only role 0 varies. On each unmarked refusal where it could open a scout enquiry, half of the time it uses the usual uniform opening. Otherwise its table chooses to skip or open toward an available blocker, based on its two incident links and any register state. Marked contacts use the original protocol. The other roles always follow the scout. There is no flag for the first refusal.

The site buys once from its share of the first positive residual received on a neighbour's high, even if the register will be useless. A phase swap installs zero. Each later accepted neighbour move, including through empty slots, applies that neighbour's permutation. Own moves leave the register alone. Only the installed symbol updates and the loaded exchange have reversible implementations here. Power, supply, copying, table storage and updating the population have separate assumptions.

First transfer the old single-decision policies to repeated use. The 48-edit memory table beats its old unpaid comparison by 0.00001826 in expected gross output. Retuning the unpaid policy alone beats both. For each local view, weight the continuation value after each possible action by visits under the current policy. Choose the largest sum. Recompute until no change is suggested (29 edits, then 3, then 0). From this resident, allow the same one-step refinement for each register, stratifying visits by symbol including the uninstalled state. Evaluate the resulting fixed rules on their own recurrent distributions. Optimisation uses gross output. This procedure need not find a global optimum.

| Table refinement | Edits | Gross gain over retuned resident | Change in clock probability |
|---|---:|---:|---:|
| Purchase flag only | 33 | $8.85213\,10^{-7}$ | $+8.205\,10^{-10}$ |
| Reversible bit | 40 | $1.55659\,10^{-6}$ | $-8.038\,10^{-9}$ |
| Commuting trit | 45 | $2.01202\,10^{-6}$ | $-1.73236\,10^{-8}$ |
| Order-sensitive trit | 50 | $3.54290\,10^{-6}$ | $-1.84256\,10^{-8}$ |

The controls use the best commuting wirings from the earlier one-use trial. The last row swaps $(1,2)$ on the left and $(0,1)$ on the right. The resident earns 36.6478636325 with clock probability 0.000805693881. Purchase probability is about 0.5328781275. The installation flag itself is informative. The comparison establishes a gain for specified controllers, without isolating a universal advantage of noncommutation or a cost for table complexity.

## Overlapping neighbourhoods

Place $n\ge7$ sites on a ring. Each centre $i$ runs a fresh triangle with roles $(i,i+1,i-1)$ and only its own inherited variant expressed. A site also gets shares as a passive neighbour in the two adjacent games. Only the rule propagates. No register contents pass to offspring. Count the actual dividend of the last offer in each game, with zero padding after extinction. Deduct a fee only if installed at that offer. The expected last payout is $1/64$ of the discounted sum since the independent stopping probability is $1/64$ on each offer.

Use a fixed price $c=3.9\times10^{-6}$. Write $G$ for the last row's gross gain in discounted units, $N$ for its installation probability and $z_i$ for the inherited zero or one. Set

$$ b=G/3,\quad a=b-cN,\qquad
 64\,\mathbb E W_i=\text{constant}+a z_i+b(z_{i-1}+z_{i+1}). $$

Here $-b<a<0$, equivalently $G/3<cN<2G/3$. A lone adopter loses. A pair surrounded by residents changes each member's own mean by $(a+b)/64>0$ relative to a wholly resident ring. Increasing the price to $5\times10^{-6}$ makes even that contrast negative.

After payouts choose a vacancy uniformly. Its left and right neighbours compete to fill it. The left wins with probability $1/2+(W_L-W_R)/80$. Each terminal dividend before sharing lies in $[0,40]$, with the price paid only from an affordable share. Three shares keep $W_i$ in $[0,40]$. Linearity lets us average even correlated payouts, provided each round has the stated marginal laws conditional on the current ring. This competition rule, the spatial overlap and the round structure are supplied. The model replaces an explicit assortment parameter with local reproduction.

## One starting copy

The block of copies stays contiguous. Put $x=a/2560$, $y=(a+b)/2560$, $C=1+x$, $D=1-x$, $U=1+y$, $V=1-y$. Count boundary vacancies, comparing contestants **before** the vacancy. At size one, either neighbouring vacancy compares the lone copy with a resident two sites away, whereas a vacancy at the copy certainly removes it. At interior sizes a contestant at the front has one supporting neighbour and faces a resident with none when growing. The reverse contest compares a resident with one supporting neighbour to an adopter with two. The boundary corrections give

| Number of copies | $nT_+$ | $nT_-$ |
|---|---:|---:|
| 1 | $C$ | 1 |
| 2 | $U$ | $D$ |
| $3,\ldots,n-3$ | $U$ | $V$ |
| $n-2$ | $C$ | $V$ |
| $n-1$ | 1 | $D$ |

Every interior block can shrink or grow with positive probability, so absorption occurs almost surely on this finite chain. The harmonic equation for takeover probability gives successive differences in ratio $T_-/T_+$. Sum those differences to one. With $r=V/U$ and $R=r^{n-4}$ the probability from one copy is $1/H_n$ where

$$ H_n=1+\sum_{j=1}^{n-1}\prod_{k=1}^j\frac{T_-(k)}{T_+(k)}
 =1+\frac1C+\frac{D(1-R)}{2yC}+\frac{D(1+D)R}{C^2}. $$

The exact checker tests both extremes of the certified input box. Increasing $G$ or decreasing $N$ increases $x,y$, lowering every down/up ratio weakly. Both extremes give $H_n>n$ for $7\le n\le10$ and $H_{11}<11$. Because $H_n$ is a constant plus a multiple of $r^{n-4}$, its successive increments satisfy $\Delta H_{n+1}=r\Delta H_n$. With $0<r<1$ and $\Delta H_{10}<1$, every later increment is below one. This proves the claimed strict sign for all larger rings.

**Countercontrol.** Instead pick an adjacent edge uniformly and let its winner copy over its loser by the same lottery. On either mixed edge the adopter's expected contrast in discounted units is $a-b$ when one type is a singleton and $a$ otherwise. Both are negative. Every down/up ratio exceeds one and takeover is less likely than neutrality for every size considered.

## Reproduction and proof boundary

From this directory with Python 3.10+ and a C++17 compiler supporting 128-bit integers, use

```sh
c++ -std=c++17 -O2 kit_trit_solve.cpp -o /tmp/trit-values
c++ -std=c++17 -O2 kit_vacancy_visits.cpp -o /tmp/visit-counts
python3 -B kit_vacancy.py /tmp/trit-values /tmp/visit-counts
python3 -B kit_vacancy_ring.py
```

The code reconstructs action rows for 62,875 physical states and checks their default projections against the earlier graph. The C++ candidate $z$ uses integer units of $1/(9\cdot10^{25})$. Python checks the sum norm of $z-b_0-(63/64)P^\top z$ for initial mass $b_0$. The transition matrix is substochastic. Multiplying the residual norm by 64 bounds the visit error below $10^{-14}$, hence gross error below $4\times10^{-13}$ per rule and tree error below $10^{-14}/64$. The ring checker uses wider bounds and checks 672 block and endpoint cases directly. The policy search only proposes tables. The certificate evaluates the chosen tables.

Run `lake env lean -DwarningAsError=true /path/to/KitVacancy.lean` with mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Nine lemmas cover the lottery, sign window, harmonic identity, geometric recurrence and propagation beyond the crossing. All use only the standard foundations. The stochastic reduction, model interpretation and counting argument are written here. The transition and payoff checks are executable arithmetic. This example assumes ordered offers and a separate replacement process. It does not derive chronology from an unordered substrate.
