# Can two signals supply their own timing reference?

Two four-tick signals can communicate whether two unknown signs agree even when neither sign can be guessed better than chance. If their timing shifts together, they communicate both signs. An external start label is unnecessary for this task.

## The same two oscillators

Use the [calibration block](RESONANT_INPUT.md) twice. The reference has coefficients (a,b,d), the message (au,b,dv). The five signs a,b,d,u,v are independent and fair. The answers are u and v. Both transmissions share b. Start each receiver at zero and read it after a full block. A cyclic change of starting point turns its three coordinates by

    (x,y,z) ↦ (−y,x,−z).

Thus −xyz survives every turn. It equals 16abd on the reference and 16abduv on the message. Multiply the readings and divide by 256 to obtain uv. This calculation needs no alignment between the two blocks.

When both starting offsets are independent and uniform, reversing u and v together simply moves the message along the same cycle by one tick in one direction or the other. Both possibilities have equal weight for every observation. Even an observer keeping both complete waveforms can get only half the individual questions right on average. Yet the agreement question is always answerable. Giving the message a fresh independent b removes that advantage.

## How much alignment is enough?

When the offsets differ by an even number of ticks, the two z coordinates multiply to 16v. Knowing v and uv gives u. An odd difference reverses both decoded answers, so a known odd lag works equally well.

| Timing law | Best individual accuracy | Accuracy on agreement |
| --- | ---: | ---: |
| Common unknown offset | 1 | 1 |
| Unknown even difference | 1 | 1 |
| Independent uniform offsets | 1/2 | 1 |
| Independent uniform offsets and independently redrawn b | 1/2 | 1/2 |

A preliminary message can replace direct information about the lag. Give it the same d and an arbitrary first sign w. If its offset and the later message's offset have matching parity, multiplying their z readings recovers 16v even when the reference has drifted away. The known second sign in this preliminary message and the stable timing are resources supplied to the model.

## When is timing worth paying for?

Suppose the difference is uniform within each parity class, independently of the signs, with the absolute reference offset uniform and independent. For each full observation the compatible alternatives (u,v) and (−u,−v) correspond to opposite lag parities. Shifting the message by one tick pairs their histories, so the more likely parity gives optimal accuracy. If the rarer parity has probability p, each answer is right with probability 1−p. At the earlier price of 2.2 and reward of six times the improvement over chance, the individual answer pays exactly when p < 2/15. This omits the cost of additional signals and their processing.

Uniformity within parity matters. With probabilities (1/2, 1/4, 0, 1/4) on differences 0 through 3, parity is balanced but individual accuracy can reach 5/8. The exact offset distribution can carry information too.

## Evidence

[Lean](../lean/mathlib/Unification/Signalling/RelativeInput.lean) checks the invariant, orbit ambiguity, aligned recovery, preliminary message and price arithmetic. The symmetry argument for optimal inference is above. [Python](../checks/verify_relative_input.py) enumerates full observations for the controls, 31 symmetric delay laws and 1,024 preliminary-message cases. The block boundaries, tick size, shared coefficients and oscillator dynamics are assumed. Nothing here selects a common frequency or explains how two systems first lock.

```sh
(cd lean/mathlib && lake build Unification.Signalling.RelativeInput)
python3 -B checks/verify_relative_input.py
```
