# Can a shared clock make communication worth paying for?

[Lean](KitRouting.lean) · [Exact replay](kit_routing.py) · [Fuel model](KIT_TANKS.md) · [Local drive](KIT_DRIVE.md)

Four oscillators start with eager gates. Nobody knows how to wait. The two interior sites have no inherited permission to change a gate copy. Their controller sends nothing and ignores its input. Copying mistakes can alter one bit at a time.

**When a pulse costs one to six packets, selection eventually puts at least 98% of the population on one communication rule. At seven to ten packets, at least 98% instead use silent rules.** This holds in a deterministic infinite population with the small positive mutation rates specified below. All 64 one-way Boolean controllers compete. The channel, allocation switch and inheritance machinery are supplied. The meaning of the pulse and whether to use it are selected.

At price two the selected population completes more shared work than any silent controller under the same independent seller draws. Nobody earns anything just for sending, agreeing or completing a shared round.

## A failed prediction in the earlier model

The [two parity laws](KIT_TANKS.md) competed to decide which of sites 0 and 1 got an extra twenty fuel packets. Allow every Boolean function of the two supply bits to compete at no routing cost. Sending the bonus to site 1 wins in **all four** contexts whenever some sellers can change copies. Here are the increases in total seller receipts from assigning it there, summed over the 27 phase starts.

| Supply bits | FA sellers | AA sellers |
|---|---:|---:|
| 00 | 720 | 444 |
| 01 | 876 | 600 |
| 10 | 2,328 | 864 |
| 11 | 2,748 | 1,272 |

The other two seller pairs are indifferent. The earlier parity result holds within its two-rule contest. Unrestricted selection in that environment discards the dependence on both bits.

## Two private supplies and one paid pulse

Move the choice to the two interior sellers. Each has an independent fair local bit, $u$ at site 1 and $v$ at site 2. A high bit supplies fifty extra fuel packets. A movable bundle contains twenty more. Site 2 may send a pulse $m=s(v)$. Site 1 receives the bit and chooses $w=r(u,m)$. Its only access to $v$ is through $m$. Initial tanks after the transaction are

$$
 (200,\ 120+50u+20w,\ 120+50v+20(1-w)-km,\ 200).
$$

The fee $k$ is a nonnegative integer up to ten. A pulse removes actual fuel from its sender even if ignored. The twenty packets go to site 1 when $w=1$, otherwise site 2. The two decisions can be computed reversibly by XOR into blank registers, retaining the inputs and using $w$ to steer the bundle. Fuel that pays for a pulse leaves the available stores. We supply the encounter, prepared registers, routing hardware and price. There is no charge for silence or for the gates themselves.

The inherited controller has six bits in order $s(0),s(1),r(0,0),r(0,1),r(1,0),r(1,1)$. Every deterministic sender and receiver of this form is allowed. A constant sender, a receiver that ignores the message and the opposite signal convention all compete.

Use the [four-site motor, shutter, price and contact rules](KIT_DRIVE.md) with [full payment for vacant slots](KIT_TANKS.md) and no common earnings deadline. F copies a gate faithfully. A permits a change in a particular price quadrant. These are rules for copying local gates during a lifetime. Inheritance errors between lifetimes are a separate mechanism. Each group draws one controller and two independent seller rules with common A frequency $p$, independently of the controller. Phases and fuel cues are fresh.

All initial tanks are at least 110 packets. For every controller, FA and AA reach a full working path from the same 15 of 27 phase arrangements. FF and AF never do. Once the full path is working, adjacent move counts stay within two of each other from that point as long as they can advance. The pulse changes **how long** groups work together. It never changes which launches first coordinate. Ending the trial at maturity or loss of the last link makes the controllers equal in seller receipts.

## What the pulse means

At high A frequency the winning word at prices one through six is `010100` (decimal 20). **Site 2 signals when well supplied. Site 1 takes the movable bundle only if it is short and its neighbour is well supplied.** This is the joint rule $w=(1-u)v$. It cannot be implemented by observing either cue alone. It has ordinary pairwise correlations as well.

The table uses AA earnings summed over four cues and 27 starts. Each seller spends two packets per accepted move, so odd prices have the same effect as the next even price. An odd packet left at site 2 cannot pay for a move.

| Pulse price | Best controller that sometimes sends, minus best silent | Winners in decimal |
|---|---:|---|
| 0 | +1,524 | 20, 40 |
| 1–2 | +1,164 | 20 |
| 3–4 | +504 | 20 |
| 5–6 | +156 | 20 |
| 7–8 | −324 | 0, 1, 4, 5 |
| 9–10 | −744 | 0, 1, 4, 5 |

The two free codes use opposite conventions to implement the same allocation. Charging for a pulse breaks the tie even though both codes send equally often. The packet matters more when its sender is short. The four winning silent words all leave the movable bundle at site 2 and differ only on unused receiver entries.

At price two, AA with silent word `000000` earns 71,924. Enabling the receiver alone (`000100`) changes nothing. Enabling only the well-supplied sender (`010000`) lowers receipts to 71,780. Together the two changes earn 73,088. **No one-bit change from silence is strictly better against AA.** Neutral changes can prepare a useful response before a signal exists. This is an accessible path, not a claim about which mutation occurs first. During early selection the earnings ranking can differ.

## From silence to a population result

Each unit of seller surplus after purchases supplies one ticket carrying that seller’s F/A bit and the entire controller of its group. On a ticket each of its seven bits has probability $\mu$ of being the sole flip. Otherwise no bit flips. Take $0<\mu\le1/200000$. Redraw the controller from its post-mutation marginal and each seller independently from the seller marginal. **The six controller bits travel together.** There is no independence assumption between these six bits. The population is infinite, so positive weights survive however small they become. Each birth receives fresh resources. Relative earnings determine shares, with no model of absolute population growth.

Start with $p=0$ and all controllers `000000`. Use the earlier sum convention, dropping a common divisor of 108. FF and AF each pay $(3344,576)$ in site order. Write $(c,d)$ for FA and $(g,h)$ for AA, $C=c+d$ and $H=g+h$. These can be per controller or averages over the current controller distribution. The total ticket weight and A weight before mutation are

$$
 D=3920(1-p)+Cp(1-p)+Hp^2,\qquad
 Y=(3344+d)p(1-p)+Hp^2 .
$$

**Selection across groups.** For every controller and tariff the finite table gives $81000\le C\le95000$, $59000\le H\le74000$, $d-576\ge6500$, $H-c-576\ge6500$, and $d+2768-c<0$. Averaging preserves these inequalities. The within-pair Price contribution is $p(1-p)(d+2768-c)/2$, negative for interior $p$. Nevertheless

$$
 Y-pD=p(1-p)[(d-576)(1-p)+(H-c-576)p].
$$

The positive between-group term more than compensates. Since $3920\le D\le95000$, the A fraction before mutation satisfies $Y/D\ge p+p(1-p)/16$. The new fraction $p'=\mu+(1-2\mu)Y/D$ is $\mu$ at the first birth and subsequently at least $\min(0.999,1.00001p)$. It eventually stays above or at 0.999.

**Selection of the controller.** Every word earns positive receipts. A controller of frequency $b$ and weight $V$ contributes $(1-6\mu)bV/D$ to its own new frequency, and $\mu bV/D$ to each one-bit neighbour. Thus words 0 and 20 both have positive mass from generation two onward, via retained copies and $0\to4\to20$. At zero mutation the all-off initial population never leaves its starting state.

The winning set in the table has common FA and AA totals. Its AA advantage over every outsider is at least 144. For $p\ge0.999$, the ticket advantage is at least $p[144p-14000(1-p)]\ge128$. Winner weight $W$ is at most 75,000 there, so even the mean outsider weight $R$ satisfies $600R\le599W$. If winner mass is $x$, retaining only its unchanged controllers gives

$$
 x'[xW+(1-x)R]\ge(1-6\mu)xW,\qquad
 x'\ge\min(0.98,1.000001x).
$$

If no outsiders remain, any outsider weight can stand in for the unused mean. The second inequality follows by bounding $x'(599+x)$ below by $600(1-6\mu)x$. Positive frequencies under either growth bound eventually reach the indicated floor and cannot fall below it. These conservative inequalities give no short waiting-time prediction.

## Did the clock itself gain anything?

Count the minimum across the four sites of the number of accepted moves **after** full activation, zero if activation fails. A round therefore requires every site to advance. This count plays no part in weighting tickets.

At price two, summed over 108 trials, every silent word earns at most 2,794 rounds in FA and 2,054 in AA. Hence any silent mixture at any common seller frequency has expected rounds times 108 at most

$$
 2794p(1-p)+2054p^2\le2054 .
$$

Word 20 completes 2,095 AA rounds. Every word completes at least 1,741 AA rounds. Once the two frequency bounds hold, even throwing away FA work leaves

$$
 p^2[2095x+1741(1-x)]>2083 .
$$

Thus the selected population beats the silent ceiling by more than 29 rounds per 108 trials in expectation. **Independent seller draws matter.** If the two roles are assigned separately, choosing FA every time and silent word 8 already gives 2,794 rounds. A shared protocol does not beat arbitrary specialisation.

## What remains supplied

A finite path, an asymmetric local control channel at birth, independent fuel variation, joint inheritance of sender and receiver, and a population renewal rule are assumptions. Settings were explored before choosing this example. We have not derived the channel, shown how the two ends evolve independently, obtained perpetual operation from finite fuel or removed physical time. The result concerns a signal that funds further coordinated motion. It does not establish that the signal itself is a clock or that the population dynamics are microscopically reversible.

## Reproduce

Run `python3 -B kit_routing.py` in this directory with [kit_tanks.py](kit_tanks.py), [kit_drive.py](kit_drive.py) and [KitRouting.lean](KitRouting.lean). The script compares physical offers with the order-independent settlement for all 56 distinct fuel vectors, each over 108 launches, including the original routing control. It also counts actual mature moves, checks 96 receipt rows and 16 work rows against Lean inputs, and tests sample birth distributions with rational arithmetic. The offer list is a verification limit. The replay fails if it has not reached a terminal condition.

Use Lean 4.36.0 with mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and run `lake env lean -j1 -DwarningAsError=true /path/to/KitRouting.lean`. Inspect `#print axioms KitRouting.prices`, `#print axioms KitRouting.fromSilence` and `#print axioms KitRouting.extraWork`.

Lean checks all 64 policies against the supplied rows at all six even fees, the two-flip support argument, selection and eventual bounds under the stated round conditions, and the silent and selected work comparisons. The physical replay is Python. The odd-price reduction and the passage from ticket weighting to the mixture and retention hypotheses of `fromSilence` are written arguments above.
