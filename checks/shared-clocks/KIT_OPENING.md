# Can a shared rhythm tell a neighbour when silence means something?

[Lean](KitOpening.lean) · [Replay](kit_opening.py) · [Oscillators](KIT_DRIVE.md) · [Earlier price switch](KIT_ROUTING.md) · [Separate inheritance](KIT_SPLIT.md)

The earlier experiment supplied a meeting before motion began. Now two neighbours can communicate only through a working link that their activity creates. The inherited controller specifies the sender and which local events each end uses. Reading too soon gives a blank even when the sender will pay for a pulse.

**Selection favours a reliable order of actions without selecting a unique beat.** Starting from silence and eager gates, at least 98% of the controllers eventually use one of 14 timing patterns. All let the sender act before the receiver in both ways the link starts. Neither site reads the other’s timer.

The earlier cutoff at seven fuel packets depended on which site could send. At ten, the old direction favours silence. Reversing the direction keeps communication worthwhile. The two codes can make the same decision and send equally often. They spend fuel at different ends of the link.

## What the neighbours can use

Use the [four-site drive](KIT_DRIVE.md#local-rules), [finite tanks](KIT_TANKS.md) with full payment for vacant slots, and seller rules F (faithful copying) and A (can alter one gate during a sale). Left L and right R are sites 1 and 2. Their private supply bits $u,v$ are independent and fair. Initial fuel is $(200,120+50u,120+50v,200)$. Hold a further twenty packets on the link until the receiver routes them. Unused packets earn nothing.

The middle link opens only once both waiting gates are in place and the local job accounts have been funded. This happens through copying and service. The first successful low that funds these accounts finishes at state 0 or 2. **That funding move is excluded.** The following states describe the link immediately before each subsequent accepted move on it. A veto elsewhere leaves the link unchanged.

| State | Right phase minus left mod 3 | Left, right balances | Only end able to move |
|---:|---:|---:|:---:|
| 0 | 0 | 0, 2 | R |
| 1 | 1 | 0, 0 | L |
| 2 | 0 | 2, 0 | L |
| 3 | 2 | 1, 0 | R |
| 4 | 0 | 1, 1 | L |
| 5 | 2 | 0, 1 | R |

The existing job charges are one for L and two for R, with three credits at a low. The local rules take each row to the next and the last to the first. Each mover can distinguish its three rows using the gap and its own balance. The numbers in the table are for the reader.

A controller jointly specifies the sender, one nonempty subset of local rows per end, and six bits $s(0),s(1),r(0,0),r(0,1),r(1,0),r(1,1)$. In each three-bit mask the low bit marks the first row listed for that end in table order, followed by the other two rows. Each end acts once on its first chosen successful move. The sender writes $m=s(\text{own bit})$ by XOR into a blank cell, paying $k m$ from its tank even if late. The receiver reads $b$ and computes $w=r(\text{own bit},b)$, giving the bundle to L if $w=1$ and R otherwise. Thus $b=m$ if the sender has acted and zero otherwise. Retaining inputs and the cell allows reversible local logic. The prepared cell, one-use flags, hardware, escrow and free storage are supplied.

For example, let L act at its first opportunity and R at the first of states 3 and 5. From entry 0, L acts at 1 before R at 3. From entry 2, L acts at 2 before R at 3. An empty cell then means L declined to send. With both ends acting as soon as possible, R reads too soon from entry 0. No function of that early cell alone can distinguish silence from a delayed pulse.

Of 49 timing pairs, L precedes R in both starts for 14, R precedes L in both for 10, and the order changes for 25. Remembering the first chosen row at each site would repeat a successful ordering on every further six contacts while powered. Only a single decision earns consequences in this test. Repeated use would require managing registers and fuel.

## What actually happens on the drive

The four seller pairs and 27 phase arrangements give 108 launches before drawing supplies. FF and AF always lose all links. FA and AA each form a full path in 15 starts. In FA the two entry counts are 14 and 1, in AA they are 13 and 2. In all 78 failures the central opportunity never arises. No bundle moves and no fee is paid.

Every successful launch completes the six contacts before or at full activation. At those contacts the largest cumulative fuel bills across starts are $(20,56,100,65)$ by site. Up through activation they fit within $(200,110,110,200)$. Consequently even delaying the bundle and paying up to ten at either end leaves every prefix feasible. We can settle the suffix using the actual allocation less these bills. No decision tests for global activation.

## Why changing the sender changes the answer

Compare all $2\cdot7^2\cdot64=6272$ controllers. Each row below sums seller receipts in AA over 27 starts and four supply pairs. An odd fee costs the same available moves as the next even fee because an interior move uses two packets.

| Fee | Best R sender with timely read, silence allowed | Best mistimed in either direction | Selected L sender | Completed shared rounds for selected rule |
|---:|---:|---:|---:|---:|
| 1–2 | 73,088 | 73,064 | 73,256 | 2,108 |
| 3–4 | 72,428 | 72,680 | 73,172 | 2,102 |
| 5–6 | 72,080 | 72,476 | 73,004 | 2,096 |
| 7–8 | 71,924 | 72,356 | 72,848 | 2,090 |
| 9–10 | 71,924 | 72,284 | 72,716 | 2,084 |

The winner uses word `010010` (18). L signals abundance and R gives L the bundle only if R has ample fuel and L is short. Thus $w=(1-u)v$, exactly the allocation of the old R-sending word 20. Both emit on half the successful supply draws. Without a fee the allocation earns 73,448. At price ten, sending from L costs zero receipts on supply 10 and 732 on 11. Sending from R costs 1,236 on 01 and 1,032 on 11. **The amount of fuel spent is identical. How much work that fuel could have supported differs.**

### Controls that changed the interpretation

* A fixed silent controller earns at most 71,924. Randomise the received mark independently of the sender's cue, keeping its marginal frequency, actual local charge and whether the read was premature. The best rule still earns 72,068 at price two. Its chance of seeing a mark depends on the entry. Timing alone carries some information.
* Give a silent rival the entry for free and let it choose either deciding site and any local rule separately in each entry. Its ceiling rises to 72,296. The paid winner beats it at all ten prices. Even allowing a different timely one-way code and sender per entry cannot improve the winner's AA score.
* A local counter also works after activation. L can use its first accepted move on the funded link and R its second. If instead a persistent mailbox is available **from birth**, the fixed private motor order starts L,L,L,R, with the first L and first R moves accepted in all starts. The same allocation then ties the winner using the first private moves. This is an alternative with an earlier communication resource. The shared link supplies usable ordering, without establishing that only a shared clock can do so.

## From earnings to selection

Use the [joint ticket model](KIT_ROUTING.md#from-silence-to-a-population-result). Draw each seller independently with common A frequency $p$ and draw one controller independently for the group. A unit of seller receipts produces a ticket with that seller's bit and all 13 controller bits. Each specified bit has probability $0<\mu\le10^{-6}$ of being the sole flip. Otherwise the ticket is unchanged. Reject an empty mask by retaining the original ticket. Use the two post-mutation marginals for the next generation. The controller remains intact across draws. The population is infinite and resources are renewed.

Start with $p=0$, R designated, all local rows eligible and word zero. In encoding $z+64[\text{L sends}]+128l+1024r$ the positive-mass path $8064,8066,8082,8146,7122$ reaches a winner in four single flips. Positive unmutated copies persist. This is a support argument, with no claim that four generations suffice for appreciable frequency.

For each controller, write $(c,d)$ for the FA receipts and $H$ for the AA sum, $C=c+d$. FF and AF have the same pair $(3344,576)$. The pool weight is

$$D(p,C,H)=3920(1-p)+Cp(1-p)+Hp^2.$$

Lean checks the 320 supplied receipt rows through every word, direction and pair of possible order outcomes. They give $81000\le C\le95000$, $59000\le H\le74000$, $d-576,H-c-576\ge6500$ and $d+2768<c$. The earlier [within-pair term](KIT_ROUTING.md#from-silence-to-a-population-result) is negative for interior $p$ but the total change before mutation is positive. These inequalities persist under controller mixtures and give eventual $p\ge0.999$ by the earlier seller argument.

The winning AA advantage over every outsider is at least 84. Above that seller threshold the mean outsider weight $R$ and winning weight $W$ satisfy $1200R\le1199W$. At most $13\mu$ of winning copies can leave the set. For their share $x$ and next share $x'$,

$$x'[xW+(1-x)R]\ge(1-13\mu)xW,\qquad x'\ge\min(0.98,1.000001x).$$

Hence $x\ge0.98$ eventually and thereafter. Count completed work independently as the minimum number of moves across sites after activation, zero on failure. Even dropping FA work gives $p^2[2084x+1561(1-x)]>2069$ per 108 trials. The entry-informed silent rival gets at most $2794p(1-p)+2063p^2\le2063$. The comparison requires common independent seller draws. Assigning FA deliberately can beat this work bound.

The drive, successive local events, gate repertoire, roles, memory and reproduction are assumptions. The clock changes how long a formed population works. This experiment does not show how time begins, how the two ends inherit independently, or how irreversible reproduction emerges from reversible physics.

## Reproduce

Use Python 3.10+ and run `python3 -B kit_opening.py` beside [kit_routing.py](kit_routing.py), [kit_tanks.py](kit_tanks.py), [kit_drive.py](kit_drive.py) and [KitOpening.lean](KitOpening.lean). The replay checks 75,264 controller and fuel combinations over 24 distinct local histories, 88 allocations over 30 live and 78 failed launches, all prices and the receipt inputs. The live checks compare actual motor order with independent settlement. Failed paths stop before either decision. The optional `--emit` prints the input table.

With Lean 4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` available in the Lean path, run these in this directory.

```sh
lean -j1 -DwarningAsError=true -o KitRouting.olean KitRouting.lean
LEAN_PATH=".:${LEAN_PATH}" lean -j1 -DwarningAsError=true KitOpening.lean
```

The 15 Lean results include the mask counts, finite controller comparisons, positive mutation path, conditional selection and work bounds. The motor replay, finite work table, scrambled and entry-informed controls, odd-fee argument and passage from tickets to the round hypotheses rely on Python or written arguments. No global clock variable occurs in a controller.
