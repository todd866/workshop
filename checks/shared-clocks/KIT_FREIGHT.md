# When can a shared rhythm replace storage?

[Lean](KitFreight.lean) · [Physical replay](kit_freight.py) · [How the link forms](KIT_DRIVE.md) · [The single decision](KIT_OPENING.md)

Two neighbours keep supplying one another. Each has a choice at every turn. Use a packet at home, or risk putting it in a slot where the neighbour can use it more efficiently. Sending twice before the neighbour collects wastes the first packet.

**Over 30 moves per end with one slot in each direction, the best of 64 simple rules predicts whether the neighbour will move next.** It delivers 119 of 120 attempted packets across six equally weighted cases. An independent timer can count every one of its own moves and know exactly when its supplies run out. If it cannot learn the starting balance, even its best timetable falls short. With a second slot, simply sending every time beats the one-slot winner.

The first comparison concerns a **working link**. The original drive makes the link. A separate contest selects how to use it. Timing receives no bonus. The supply, conversion efficiencies, marks, partner distribution and reproduction rule are assumptions.

## Where the uncertainty comes from

Keep the four different motors, shutters, ternary phases, copying and service in [the drive](KIT_DRIVE.md#local-rules). At the funded middle link with two waiting gates, write $x$ for one end's balance at a phase tie. The other end holds $2-x$. The left job costs $k=1$, the right job $k=2$.

Each pair of accepted moves starts and ends at a tie. The end with $x\ge k$ goes first. Its neighbour goes second. The local balance then becomes $(x-k)\bmod 3$. The other end moving first leaves this end's balance unchanged until it acts. Vetoes and unrelated moves do not advance the pair. The pair is a description of the motion. Neither machine receives a pair number.

Give the ternary phase a distinguished local mark, zero. Each end begins its task on its first accepted move with its own phase zero and the link already funded and protected. Each starts with an empty outgoing slot and uses one auxiliary packet per local move for $N$ moves. The two sites need no common start pulse. At a tie their labels agree, and the follower's label is unchanged by the leader.

The first experiment used 27 relative phase choices per seller pairing. Restore the three absolute rotations of every choice. Rotating all four labels preserves every phase difference, sale and motor event. From the first funded tie, the mark is zero, two or one pairs away according to the label there. Lean `uniformLabel` proves that distinct labels give distinct starting balances. Since each set has three elements, this gives all three balances exactly once. This is a symmetry argument under uniform initial labels. It gives uncertainty to a newly engaged device without access to the earlier history.

Python followed the actual motor proposals in all $4\cdot3^4=324$ launches. The two seller pairings with an active copier on the right each produced 45 working links, 15 per starting balance. The other 234 launches never started the task. There was no additional random delay.

**The starting convention matters.** In the control that waits for the first middle tie after the entire path is funded, all 45 successful launches with both copiers active have left balance 1. A private period-three schedule can then reproduce the rule. If it knows the last move it can save the stranded packet too. The other successful seller pairing gives 42 starts at 1 and three at 0.

## The packet and its cost

Each new packet carries three energy units. The local converter recovers one unit of work if the owner keeps it. The remote converter recovers three if it receives it. A send replaces the packet in the outgoing slot. Old contents leave with the sender's spent material. At every accepted move the receiver empties its incoming slot into a fresh port. There is no extra pickup at the end. The account that powers the basic drive is separate.

The packet exchanges can be literal swaps. For each direction retain the slot, supply and receiving port, including all labels on spent packets. Exchange the supply with the slot on a send, and exchange the slot with the receiving port on a pickup. Reversing the order undoes both actions. The balance rotation also inverts. Lean `invert_tick` proves this for arbitrary payloads with a fixed rule. `packet_law` checks that a full supply and empty receiving port give the stated occupancy law. Prepared inputs, useful work extraction, disposal and reproduction still have to be provided. The result does not make that entire process reversible.

## What the winner does

The six inherited switches give one decision per balance at each end. The best rule for $N=30$ with half assortment sends unless $x=k-1$. It never asks how many turns have passed.

| Cost at this end | Send at balance | Keep at balance |
|---|---|---|
| 1 | 1, 2 | 0 |
| 2 | 0, 2 | 1 |

If this end leads, a pickup follows immediately on the link. If it follows, the next leader is determined by the new balance. The rule sends precisely when there will be a pickup before its own next move on the continuing link. This is a one-bit prediction from a local account.

For $N>0$, add over two roles and three starting balances. Write $A$ for attempts and $D$ for deliveries. The rule makes $4N$ attempts and delivers $4N-1$. The one loss is a final packet with no pickup. Suppressing a send on a final move that comes second reaches $4N-1$ deliveries without waste. Lean `optimum` proves the version with that last-packet sensor maximises $3D-cA$ for each start separately, for any $0\le c\le3$, even against a scheduler given the entire future order.

### How strong is the private alternative?

A private timer can use any length-$N$ binary word per role, even one chosen by shared randomness independent of the starting balance. It sees its own move count. It has no history before engagement, balance, pickup feedback, interarrival measurements or other cue to the hidden rotation. It has unlimited computing power given those inputs.

For one word let $a$ count its ones, $d$ count adjacent 11 pairs without wraparound, and $z$ be its final bit. Over the three starts, deliveries total

$$3a-d-kz.$$

Exactly one rotation puts any two successive sender moves together with no pickup between. The last move follows the receiver in $k$ rotations. These account for every loss. Lean `leading` and `finalMove` give the recurrences and `blind` proves both bounds by induction on arbitrary words. Average over starts and roles to get

| Quantity per end | Private timer, upper bound | Balance rule | At 30 moves, timer vs rule |
|---|---:|---:|---:|
| Extra useful work $3D-A$ | $N$ | $(8N-3)/6$ | at most 30 vs 39.5 |
| Selection score $3D-2A$ | $\lfloor N/2\rfloor$ | $(4N-3)/6$ | at most 15 vs 19.5 |

Both gaps are strict from four moves on. The selection bound is attained by repeating 10 and appending zero if necessary. Randomising the private word cannot exceed the bound. The private schedules maximising the two rows need not coincide.

## Who pays and who reproduces?

Draw the role fairly, independently of type and balance. With probability $t$ a partner has the focal type, otherwise it is a fresh population draw. Let $m$ denote mean deliveries per end in that population and let $A,D$ now be the type's averages over roles and starts. Each unit of useful work earns one offspring ticket. In a working pair the expected number is

$$W=N-A+3[tD+(1-t)m].$$

In a mixed encounter with a hoarder, the sender earns $N-A$ and the hoarder earns $N+3D$ on average. Yet the sender can invade exactly when $3tD>A$, for $D>0$. For the winner at 30 moves this requires $t>40/119$. Under random mixing alone, a hoarder beats it. The supply efficiencies and assortment set this threshold.

At $t=1/2$ the common term cancels, leaving half the second row of the table. At $t=1$ the first row determines the difference. By linearity the timing rule beats every private timer throughout $1/2\le t\le1$ for $N\ge4$. This comparison does not assume that all competitors are switches.

For the evolution experiment take $t=1/2$, $N=30$ and the 64 switch types. Lean `arms` computes their two contributions by running the packet recurrence. A switch at balance $x$ has bit value $2^x$. Encode a type by its left mask plus eight times its right mask. Starting with all switches off, there is a path of beneficial single flips.

| Type | Left, right masks | Sum of $3D-2A$ over six cases |
|---:|:---:|---:|
| 0 | 0, 0 | 0 |
| 2 | 2, 0 | 30 |
| 6 | 6, 0 | 60 |
| 14 | 6, 1 | 87 |
| 46 | 6, 5 | 117 |

Every other type scores at most 114. In an infinite population with renewed inputs, let each specified bit have probability $0<\mu\le1/200000$ of being the sole mutation, otherwise copy faithfully. Only successful pairs issue tickets. Launch conditions are independent of switch types, so the common success factor cancels. Since the intermediate types earn positive returns, winner mass is positive at generation four. This says nothing about its size then.

The winner earns $W=30+117/12+3m/2$, and the mean rival $R$ earns at most $30+114/12+3m/2$. Since $0\le m\le30$, $600R\le599W$. For current and next winner shares $p,p'$, retaining just the faithful copies gives

$$p'[pW+(1-p)R]\ge (1-6\mu)pW.$$

Lean `selection` proves **at least 98% eventually and thereafter**, given the support, unit interval and round bounds above. The conversion from the mating and mutation assumptions to those bounds is a written argument. The two ends inherit the same six-switch repertoire as one type. The contest does not derive assortment, explain reproduction, or show that the original waiting gates evolved for this new task.

## What defeats the advantage?

* **Learning.** Two successive observations of whether this end led identify its balance (Lean `two_samples`). With that information a private predictor can track the rest of the run. The gap concerns a timer denied those cues. Continual sensing is unnecessary on an undisturbed link.
* **Storage.** Give each direction space for two packets, keeping one pickup per accepted move. Sending every time delivers 174 of 180 packets across six cases at 30 moves. It earns 57 extra work units per end and a selection score of 27. The original rule still earns 39.5 and 19.5. Additional storage is free in this control.
* **Access to a known start.** The whole-path trigger above can remove the uncertainty. The population uses a recurring local order. Whether physical time itself could arise this way remains open.

## Reproduce

Use Python 3.10+ beside [kit_tanks.py](kit_tanks.py) and [kit_drive.py](kit_drive.py). The replay checks all 324 launches, 64 switch types, and 16,380 role-specific words through length 12 on each of three trajectories. The all-length bounds are proved in Lean.

Use Lean 4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` on the Lean path. From this directory run

```sh
python3 -B kit_freight.py
lean -j1 -DwarningAsError=true -o KitLoad.olean KitLoad.lean
lean -j1 -DwarningAsError=true -o KitRouting.olean KitRouting.lean
LEAN_PATH=".:${LEAN_PATH}" lean -j1 -DwarningAsError=true KitFreight.lean
```

[KitLoad](KitLoad.lean) supplies the balance update. [KitRouting](KitRouting.lean) supplies the population comparison. Python checks the link to the motor dynamics and the two-slot control. No fit to physical data is claimed.
