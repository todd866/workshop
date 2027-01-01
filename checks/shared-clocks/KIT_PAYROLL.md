# Can a shared clock earn enough to recruit another group?

[Lean certificates](KitPayroll.lean) · [Exact accounts and controls](kit_payroll.py) · [Paid contact](KIT_FRONT.md) · [Choosing a common marker](KIT_PEERS.md) · [Two random opportunities](KIT_SLACK.md)

Two loops can do their jobs at exactly the same moments. This wastes an opportunity when both try to fill the same storage cell. Varying the work split between the loops protects the group against this failure. The group can then pay to recruit a neighbour even when the useful new split earns its bearer fewer private payments.

Here the group's own marker determines when to collect and when to spend. The previous random choice of opening times is gone. In this example, a group with two different work splits can fund a new three-loop group within **308 of its own cycles** from any two starting charges. The group needs **2.4 credits** to withstand a bad start. A nine-cycle example uses the entire reserve.

## Where the energy goes

A group has one central three-site loop and two such leaves. Each contact has two rungs. Use the [paid contact rules](KIT_FRONT.md) with the centre on the left of both port-0 rungs. Each accepted move consumes one prepared 32-unit packet per incident edge. At equal counts a leader receives 32 on the sum port. It spends 14 on service, saves six for the follower and earmarks twelve as one credit. The follower receives eight on that port and uses the six for service. Only this second move clears the credit. The other 24 units in the two packets pay two difference jobs on the difference port.

At equality the left and right charges on a working rung are $24x$ and $24(1-x)$, $0\le x<1$. The jobs cost $24q$ and $24(1-q)$, with a common split fixed for this pair of moves. Left leads for $x\ge q$ including ties. Right leads otherwise. The follower gets 24 before paying its job. The new left fraction is $\{x-q\}$. This charge update is invertible given the split. It spends the same packet energy for every split.

From its marker the central loop makes three advances at port 0 before repeating that marker. It can use either of the **first two** to earmark a left lead on either working rung. There is one shared cell and at most one credit stored per cycle. When a leader moves, the other side must catch up before the same leader moves again. Thus a claim on either opening clears by the third advance. On that advance bank the stored credit and debit a recurring service bill of $3/5$ credit. Left leads on the third advance pay the corresponding private account when cleared. Other receipts leave these accounts. No second claim on the same payment is allowed.

This routing constraint matters. If every cleared credit could be pooled, every completed pair would earn one regardless of leader. The proof needs an installed cell, a load, the service policy and an external supply of packets. It does not derive those from reversibility.

## A guarantee against variable jobs

Use the two nominal splits $A=5/7$ and $B=8/11$. On each rung at each advance the split may change by up to $10^{-4}$ from its own nominal value. No statistical independence is required. If the first two splits are $a,b$, both openings on a rung miss exactly when

$$x<a,\quad 1+x-a<b,\qquad\text{equivalently}\qquad x<a+b-1.$$

Start any 77-cycle interval. Round each starting fraction on the circle to the nearest grid point of denominator 7 or 11. Write their numerators as $c,e$. At cycle $j$ the nominal grid numerators are $(c-j)\bmod7$ and $(e-2j)\bmod11$, since there are three advances per cycle. The error on a lift of either circle is at most $1/(2d)+3j/10000$ for denominator $d$. The miss threshold can rise by $2/10000$. For $j\le76$,

$$\frac1{2d}+\frac{230}{10000}<\frac1d\qquad(d=7,11).$$

Consequently a grid numerator at least 4 or 6 respectively guarantees a hit. There is enough room at the bottom to clear the threshold and at the top to exclude wraparound. The Chinese remainder theorem gives a single shift $s\bmod77$ with $c=3-s\bmod7$ and $e=5-2s\bmod11$. In fifths of a credit a lower bound for income at cycle $j$ is $L(s+j)$, where

$$L(k)=\begin{cases}0 & k\bmod7<4\ \text{and}\ (2k)\bmod11<6,\\5&\text{otherwise}.\end{cases}$$

There are 24 potential misses and 53 guaranteed payments. After 77 bills the group gains at least $265-231=34$ fifths. We may choose a new grid for each block. This argument never resets a physical charge.

The two small tables in Lean certify $0\le P(s)\le12$, $P(s+1)+3\le P(s)+L(s)$ and $77L(s)+R(s)=265+R(s+1)$ modulo the period. The first inequalities bound the deficit of every prefix by 12 fifths. The equality verifies the total. For a real example take

$$q_A=5/7+10^{-4},\quad q_B=8/11-10^{-4},\quad
x_A=2/7+10^{-3},\quad x_B=5/11-10^{-3}.$$

The first nine deposits are **000111000**. Nine bills cost 27 fifths against 15 received. A reserve of 11 fifths fails. This proves sharpness for collection before billing and the stated range of loads.

## Funding a neighbour

A new group consists of three already running, independently funded loops. The following prices are assumptions in the same units as the packets. One trial contact costs five credits for two rungs, each with hardware costing six packet units and a total charge of 24. There is no handling fee.

| Expense | Fifths of a credit |
|---|---:|
| One bridge to the parent and two internal contacts | 75 |
| Two fresh port-0 rungs for the operating loads | 25 |
| Two notices and two acknowledgements, priced at one credit each | 20 |
| New group's reserve | 12 |
| Total | 132 |

Start with a funded star. Its first pair may use [symmetric repair](KIT_PEERS.md) to choose a convention neither had. Use [directed admission](KIT_FRONT.md) for subsequent neighbours. Each new contact uses the trial setting $(1,2)$. A mismatch clears at least ten credits before a mutual veto. Use five to retry after the newcomer changes its marker, exporting other receipts. At most two retries are needed. Eleven completed pairs on each rung suffice for admission. Export those receipts too. The installation budget pays only for the first attempts. This restriction isolates the contribution of the operating cell.

After both internal contacts pass, the new centre names a future marker at least three layers ahead and tells the leaves, which acknowledge the target. Assume a finite local handshake before either party can pass the target. At each affected rung replace the trial hardware as part of reaching equality there, before either end can advance on the new layer. At that instant the previous follower has cleared its obligation. The aligned counts identify the same layer on both ends. The two swaps need not be simultaneous. No oscillator phase or other working charge is reset. The two fresh fractions can be arbitrary. Only the new jobs start there.

A ready parent keeps 12 fifths and sets aside 132 when the balance reaches 144. Apply the cap of 144 **after** collection and billing. Any excess exits. Keep at most one installation in progress per parent. While busy the account may fill to the cap. After any withdrawal it retains the full reserve. In four blocks of 77 cycles the gain before capping is at least 136 fifths. Thus the threshold must have been reached within 308 cycles of a ready request. The same bound applies after each withdrawal if the next request is immediate. During a delay the cap cannot cause insolvency, since the prefix guarantee restarts from any full balance. Completion may take longer. There is no bound in seconds.

For a fixed finite tree of requests, serve local requests in a fixed finite queue. Apply the [maximal interleaving argument](KIT_FRONT.md#growth-under-local-moves) to the engaged component. Each target has finitely many preparation, mount, retry and replacement events. Count differences stay bounded across mounted links. Infinite motion without another installation event would force every engaged port to advance indefinitely. A park or a forbidden layer prevents this. Otherwise the next pending admission, swap or funded offer must happen. At a finite stop, a detached target can advance to its marker, a ready pair can mount, or a waiting loop points to its blocking neighbour. In the last case a finite tree forces a mutual veto, impossible on accepted links and repairable on a trial. Notices and swaps are local actions whenever enabled. These claims assume willing recruits, no unrelated infinite event stream and the mixed operating policy on each reproducing group. A supplied tree and reliable control are substantial premises.

## A copying disadvantage inside a successful group

Consider just one round with two founders, AA and AB. Give both 18 fifths, the exact nominal splits and the same initial fraction $13/14$ on every working rung. Compare after 118 local cycles each. This is an accounting cut, with no shared deadline. The first funded offer determines the length in this example.

| Founder | Lowest balance | Highest before cycle 118 | Balance at 118 before withdrawal | Private credits |
|---|---:|---:|---:|---:|
| AA | 2 | 26 | 4 | 34 and 34 |
| AB | 18 | 142 | 144 | 34 and 32 |

Both parents remain. Only AB can fund a child. After the last private claims clear, draw two distinct private receipts uniformly without replacement from AB's 66. Each pays to transmit its issuing split to one child position. This is an explicit inheritance rule. Subsequent receipts stay outside this round. There is no reward for phase agreement. Within AB the expected B share of new positions is $32/66=16/33<1/2$. Across the two parents and the new child the expected B share rises from $1/4$ to

$$\frac{1+2(16/33)}6=\frac{65}{198}\approx32.83\%.$$

Including the retained parents, group mean descendant counts per position are 1 and 2. Within AB the two expected counts are $67/33$ for A and $65/33$ for B. Weight the two founders equally. The Price decomposition gives

$$\frac32\left(\frac{65}{198}-\frac14\right)
=\underbrace{\frac18}_{\text{between groups}}
-\underbrace{\frac1{132}}_{\text{within groups}}.$$

There are 4,290 ordered draws. Only 2,176 produce another mixed group. This is a one-round expectation. The unlimited tree argument above requires mixed groups to keep their two roles. The lottery alone does **not** ensure this.

## What wins and what does not

With starts at $1/2$ and the smaller 12-fifth reserve, AA fails on cycle 46 and BB on 31. AB pays for a first child on cycle 126. With the controller kept running to compare potential production, the respective 77-cycle totals are 44, 42 and 62 credits. The lead decisions survive changes of at most $10^{-4}$ in each initial fraction and each split over those 231 moves. The total possible shift $232/10000$ is smaller than the nearest decision boundary distance $1/22$.

**Staggered AA wins outright** if prepared at $0$ and $1/2$ under the nominal loads. Its two miss intervals have length $3/7<1/2$ and stay disjoint. It fills every cycle and pays for a first child on cycle 66. Diversity here buys a guarantee against unknown preparations. It is not uniquely optimal.

With fixed operating loads rationally independent together with one, the two working charges per group translate by $-3q$ per common marker period. The [torus argument](KIT_FRONT.md#what-one-public-clock-leaves-free) allows $2N$ independent directions for $N$ installed groups. The rational nominal example has period 77. The result permits extensive hidden motion and gives no preference for irrational frequencies. Reversible translations coexist with directed spending, exported energy, stored decisions and supplied assembly. The origin of those asymmetries remains open.

## Verification

Run `python3 -B kit_payroll.py` and `lean -j1 -DwarningAsError=true KitPayroll.lean` with Python 3.10+ and Lean 4.36.0 with mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The 13 Lean theorems check the miss test, margins, finite certificates, prefix induction, prices, four-block bound, nominal founder accounts and selection arithmetic. Python independently checks all 77 grid pairs, 5,929 prefixes, the exact shortfall, phase controls, all 4,290 draws and 96 eight-block histories. The lift and grid argument, scheduling, inheritance model and dimension claim are written arguments. No simulation constitutes a check of all possible loads.
