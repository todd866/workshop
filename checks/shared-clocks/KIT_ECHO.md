# Can a population discover a shared timing convention without a last move?

[Lean theorems](KitEcho.lean) · [Exact replay](kit_echo.py) · [Earlier deadline control](KIT_SUBSTITUTION.md) · [The working link](KIT_FREIGHT.md)

The last-packet rule mattered in the previous experiment. Giving everyone one more pickup erased the distinction between four leading strategies. Here the link runs continuously. A packet can still be worth **more after two contacts than after one**, because a second local rotation can return energy to the mode the receiver can use.

Start with all sites keeping their packets and both ports turning the same way. Each copied switch has the same chance of being the one that changes. There are two successful conventions. **The first substitution on the common route earns nothing.** It reverses one port on a machine that sends nothing. Once that neutral change spreads, both directions of transport can pay.

* At 1,024 sites an explicit lower bound for visiting one of the two uniform conventions exceeds 99.92% by a very long deadline under the specified rare copying law.
* From 32 sites upwards a single carrier of either convention beats neutral takeover probability against each of the other 254 types. It falls below neutrality against its mirror.
* Each port can have an independently moving local phase. With the bounded phase increments below, the invasion comparison against the 254 still holds from 64 sites upwards. The discovery probability is for the fixed-frame case only.

These are model results. The rules select when to send and which port directions fit together. They assume operating oscillator links, supplies, a particular converter, inheritance and vacancy draws. There is no derivation of microscopic time or irreversible reproduction here.

## A packet whose energy returns

Use the funded, protected ternary link from [the motor construction](KIT_DRIVE.md). In cyclic order the acting side and its balance before the move are

```text
R2  L0  L2  R0  L1  R1  |  R2  L0  L2  R0  L1  R1  | ...
```

This follows from the two local charges 1 and 2 and the complementary balances. The bars are for reading. Rotating the word changes nothing. Each side has one isolated sending opportunity and one run of two opportunities between pickups. We count accepted moves on this link, with no assertion about how much physical time separates them. Each edge of the ring has its own equipment, rotation of the word and motor history.

Each direction has one slot. On each accepted move, the moving end first acts on both slots with a rotation of $+\pi/4$ or $-\pi/4$ according to its own port. It collects its incoming packet and either keeps its fresh supply at home or sends it by replacing the outgoing packet. A fresh packet has amplitudes $(1,0)$ and energy three. The local converter returns one unit for a packet kept at home. A remote pickup returns three times the energy fraction in the first mode. Unused energy leaves through other ports. Empty slots have zero amplitude. Replacements can swap out the whole old pair. The rotations preserve squared norm and invert by changing the sign. Recovering a complete history would also require retaining exchanged material and the work and disposal records.

| Choice | Moves acting on the packet | Usable work |
|---|---|---:|
| Isolated or late send | Receiver | 1.5 |
| Early send, no overwrite, opposite port directions | Sender then receiver | 3 |
| Early send, no overwrite, equal directions | Sender then receiver | 0 |
| Early send overwritten | Packet leaves with spent material | 0 at the receiver |

No timing bonus or matching term enters the lottery. Both directions give exactly the same one-contact return. The two-contact effect follows from composing the rotations. If the converter can take energy equally from both modes, all intact packets yield three. This removes the orientation advantage. The ability to use only one mode is essential.

## Why the shared order matters

Number the six send bits as in the earlier model. Bits 0–2 act when occupying the left end, bits 3–5 at the right, in order of balance. Bits 6 and 7 independently set the two rotation directions. In a uniform population a bond has opposite port directions exactly when those two inherited bits differ.

The two conventions, **81 and 145**, send at L0 and R1 only. To see why, consider an interior boundary between two large blocks with the same compatible port layout. The [vacancy comparison](KIT_NEIGHBOURS.md) counts the change in work delivered minus twice the private work forgone. An isolated or late send has contrast $1.5-2=-0.5$. An early send left intact has contrast $3-2=1$. Sending twice wastes the first packet. Lean checks all eight schedules per role. This interior comparison uses fixed compatible orientations. The full test below allows the competitor's port directions to change as well.

A private timer can use any binary word, including an aperiodic one, if it has no information about its uniformly unknown cyclic offset. Across the three offsets each attempted send is once isolated, once late and once early. Even with compatible ports it contributes at most $1.5+1.5+3-3\cdot2=0$ in summed contrast. Following it with another send reduces that sum by three. Attribute each delivery to its originating send, looking one move ahead for overwrite. This works on every finite prefix with the actual following action. It allows random words independent of the offset. Feedback about the order can remove this restriction. The comparison concerns expected contrast at a common prefix length, not the best separate subsequence for each offset.

**A different rule produces more work.** A uniform population of 81 earns ten per site per trial. Adding both isolated sends gives 91 and raises output to eleven, the maximum, also reached by 155. At a mixed boundary each extra send gives the other party 1.5 but costs the sender one. The local competition selects against that extra generosity. A gain in the common work account alone cannot predict which convention spreads.

## The local contest

A vacancy request samples a site uniformly. Before replacement, its adjacent contestants use the next receipts from both incident bonds. On each port discard one move after the request, then use the next three local moves, with a fresh supply for each. The first pickup clears any old stock. The next three cover the full local cycle at any offset. Neither endpoint has to know a global count. Complete one competition before starting another. Extra work outside these windows is not reused in a lottery. This assumes a serial order of replacement requests and continued activity. It never ends or empties a link to settle a bill.

A contestant earns at most six units at home plus up to six on each incoming side. Give each an independent chance equal to its realised work divided by 18, breaking ties fairly. Use twice-work units, so the capacity is 36. For sites with consecutive types $l,x,r$, write $W(l,x,r)$ for twice the work of $x$. It equals 12 minus twice its number of send bits, plus the two incoming entries from the table, doubled. The probability the left neighbour wins is $1/2+(W_L-W_R)/72$. No agent reads a population score.

With no further errors a single mutant $x$ stays in one contiguous block until loss or takeover against resident $y$. Define

$$
B(x,y)=W(y,x,x)+W(x,x,y),\quad
A(x,y)=72+2[W(y,x,y)-W(y,y,y)],
$$
$$
U(x,y)=72+B(x,y)-2W(y,y,y),\qquad
I(x,y)=72+B(x,y)-B(y,x).
$$

The up and down weights have common denominator $72n$. A prime exchanges $x,y$.

| Block length | Up | Down |
|---|---:|---:|
| 1 | $A$ | 72 |
| 2 | $U$ | $I'$ |
| 3 through $n-3$ | $U$ | $U'$ |
| $n-2$ | $I$ | $U'$ |
| $n-1$ | 72 | $A'$ |

For example, at an interior length there are two possible outward vacancies. The mutant contestants contribute their two boundary returns and the residents twice their interior return. At length two an inward vacancy compares the two boundary types instead. Singletons have the same type on both sides of their own vacancy. Python also sums the individual lottery probabilities directly.

### Invasion and symmetry

Let $H_n$ be one over the probability of takeover from a single copy. With the five down/up ratios $p,q,r,b,e$ in table order, put $k=n-5$ for the number of interior rows. The harmonic equation makes each successive difference of the takeover probabilities equal to the preceding difference times the corresponding ratio. Their sum is one. Hence

$$
H_n=1+p+pq\left(\sum_{i=0}^k r^i+r^k b(1+e)\right),\qquad
H_{n+1}=r H_n+(1-r)(1+p)+pq.
$$

For 81 against each rival except 145, Lean verifies the integer form of $H_{32}<32$, $0<r<1$ and $pq+(1-r)(1+p-32)\le1$. Induction and the harmonic equation give takeover probability above $1/n$ at every $n\ge32$. Flipping both direction bits everywhere leaves every physical return unchanged. At 31 sites, opponents 147 and 153 still defeat this test. Against the mirror the exact takeover probability is $5/(9n-11)$ in either direction. Both mirror conventions resist a lone carrier of the other. This does not imply two domains will coexist forever.

At 32 sites the neutral probability is 3.125%. One 81 takes over the silent type 0 with probability 12.41% and silent 64 with 7.69%. Against 145 it has only 1.81%. All three comparisons use the same schedule.

## How a population starting at zero discovers the convention

First isolate single copying errors as in [the previous coupling](KIT_SUBSTITUTION.md#continuing-errors-at-a-finite-deadline). A challenge flips one of eight uniformly chosen bits in a single newborn. Count one challenge whether that mutant spreads or disappears. For a lower bound, discard every path as soon as a uniform type outside these ten takes over.

| Stage | Types | What has changed |
|---|---|---|
| A | 0, 192 | Silent, both ports turn alike |
| B | 64, 128 | Silent, ports turn oppositely |
| C | 65, 80, 129, 144 | One early send |
| D | 81, 145 | Both early sends |

The replay groups exact fixation probabilities by destination and checks that every type within a stage gives the same four sums. The missing mass accounts for discarded paths. There is no fitness advantage at all for the first successful change along A to B. Its two alternatives each fix with probability $1/n$ when proposed. A direct start by sending instead has $U<U'$ for every one-bit proposal at A.

At B, either useful addition and at C the remaining addition have $U=74$, $U'=70$. Each has a positive limiting fixation probability from the formula above. Other successful exits, except for B back to A, are exponentially unlikely as $n$ increases because $r>1$. In particular all eight one-bit exits from D have that property.

This gives a limiting discovery law. From A the probability per challenge of a move to B is exactly $1/(4n)$. All other exits have vanishing total probability over $O(n)$ challenges by a union bound. Once at B, the two useful steps take a bounded mean number of challenges until success or diversion, since the proposed upward moves have probabilities bounded below for large $n$. A return to A during that passage costs probability $O(1/n)$. For fixed $t>0$, allow the last $\lceil\sqrt n\rceil$ challenges for the passage. The probability of needing more tends to zero and entering B in that last window also has vanishing probability. Thus

$$
\Pr(\text{visit D by }\lfloor tn\rfloor\text{ isolated challenges})\longrightarrow 1-e^{-t/4}.
$$

In this limit the waiting time comes from a **neutral change in how future signals would be handled**. Neither initial signalling nor a preferred handedness is required. With the direction bits frozen at zero, a two-contact echo is impossible on a uniform ring.

### A finite check with errors still enabled

Start at 0 with $n=1024$. For $K=32768$ isolated challenges, the surviving mass in D at the end is greater than 0.999575. The code rounds each nonnegative transition and propagated entry down at scale $10^{36}$. It even discards some histories that already visited D. For an allowed starting stage and any adjacent mutant, mean vacancies until absorption are below 836,113. This uses the difference equation in [the earlier note](KIT_SUBSTITUTION.md#continuing-errors-at-a-finite-deadline) with capacity 36.

Now let every replacement independently flip one uniformly chosen bit with probability $\mu=10^{-14}$, even while several types coexist. Couple to the isolated process until the first interfering mark, stopping the estimate if the route leaves the ten allowed types. Over the first $K$ excursions the chance of interference before stopping is at most $K\mu\cdot836113$. By $M=2K/\mu$ vacancies the mark count has mean $2K$ and variance at most $2K$. The probability of at most $K$ marks is at most $2/K$. With at least $K+1$ marks and no interference the first $K$ excursions have finished, including the final absorption. Therefore

$$
\Pr(\text{visit D by }M) > 0.999575-K\mu\cdot836113-2/K > 0.9992.
$$

That is a first visit by $6.5536\times10^{18}$ vacancies. It is a deliberately rare-error comparison. Neither fast discovery in physical time nor permanent fixation under further errors follows.

## Independent private motion can affect the work

Give each directional slot its own planar rotation $R$ and make each amplitude a two-vector. A kick with sign $s\in\{-1,1\}$ maps

$$
(x,y)\mapsto (x-sR^{-1}y,\ y+sRx)/\sqrt2.
$$

The cross terms cancel in the norm and the opposite sign in the same frame undoes the kick. From a unit payload $(v,0)$ the first usable fraction is always one half. If the next frame is $S$ and the two signs are $s,t$, the usable vector after two kicks is $(v-stS^{-1}Rv)/2$. Its squared norm is $(1-st\cos\delta)/2$, where $\delta$ is the angle between the frames. This is an actual influence of the motion between contacts on the return. For opposite signs an early packet has positive interior contrast against compatible hoarding precisely when $\cos\delta>1/3$ at fixed increment. A half-turn reverses the preferred relative orientation.

Assume $\cos\delta\ge49/50$ at each such comparison. There can be $2n$ separately chosen rotor motions, one per directed slot, with unrelated initial angles and different increments. For instance each can advance by its own fixed angle of magnitude below 0.2 radians on each accepted edge contact. There is no requirement for their orientations to stay close to one another. This example does assume bounded change within a slot. It permits a number of independent moving angles proportional to population size. It does not prove their independent state can be learned from these work totals.

Each port changes one two-contact receipt by at most $6/100$ in twice-work units. Each contestant's total changes by at most $12/100$, one vacancy difference by at most $24/100$, and a two-boundary weight by at most $12/25$. Replace each table row $(u,d)$ by the pessimistic pair $(25u-12,25d+12)$. For all 59 distinct profiles against the 254 alternatives, the exact replay checks $H_{64}<64$, $0<r<1$ and $pq+(1-r)(1+p-64)<1$. The same induction works for all larger rings.

Even for varying phases, the increasing harmonic hitting function of the pessimistic chain is a submartingale of the true block length. Its positive successive differences balance the pessimistic up and down weights, so the actual conditional drift is nonnegative. Positive lower bounds on outward probabilities give almost sure absorption on each finite ring by repeated blocks of at most $n$ draws. Taking the bounded limit proves the invasion comparison. Conditional on the past, vacancy sites and lottery draws must remain fair. The uniform per-row bounds hold even if phases depend on which vacancy was requested. No Markov assumption on block length alone is needed.

## Reproduction and proof scope

Run here with Python 3.10+, Lean 4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` on the Lean path.

```sh
python3 -B kit_echo.py
export LEAN_PATH=".:${LEAN_PATH}"
for module in KitLoad KitRouting KitFreight KitNeighbours; do
  lean -j1 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
lean -j1 -DwarningAsError=true KitEcho.lean
```

Lean checks the rotation identities, the order and private-word comparisons, the integer recurrence and all-size implication given the harmonic weights, the output comparison, reflection and mirror identity, selected mutations, the final scalar probability inequality and the phase and drift inequalities. Python checks 10,368 rolling receipt windows, literal lotteries for 2,542 ordered pairs at two sizes, the discovery calculation, 2,916 two-kick examples and the perturbed profiles. The identification of the physical process with the weights, the random-process arguments, limiting law and interpretation are written arguments.
