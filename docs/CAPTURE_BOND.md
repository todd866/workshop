# Can a group keep its organisation without producing more offspring?

Every group gets one successor. Groups that capture a packet can use it to maintain physical contacts during replacement. Those contacts decide which parts stay together. No separate instruction specifies whether a successor should assemble from one group or several.

The result depends on where the material goes. Starting from equally frequent link patterns, a reliable arrangement spreads if groups can retain their own capture and the material sometimes keeps the group connected. Shuffling the same supply across groups leaves the frequencies unchanged.

## What carries over?

Use the four participants in the [attendance ring](ARRIVAL_CYCLE.md) at retention 0.30. The inherited features are the four local comparison offsets. The physical contacts holding neighbours together during replacement are separate and last only one transition.

An odd group always captures a packet. An even group misses with probability z = 41801/640000. Without a packet every physical contact fails. Given a packet, each of four contacts independently survives with probability s. The group stays connected when at least three contacts hold, giving probability

    r = s⁴ + 4(1−s)s³.

The successor keeps the connected component containing position zero. An independent donor supplies the missing positions. Start uniformly across all 16 arrangements. Conditioning on a contact mask weights parents only by parity, so the parents remain uniform within each class. The [partial exchange argument](CYCLE_EXCHANGE.md) makes every disconnected successor equally likely to be odd or even. Independent complementary blocks restore a uniform pattern. Connected groups retain the original arrangement.

## The supply control

Let p be the odd fraction and W(p) = 1−z(1−p) the mean capture. With local use, odd groups stay connected with probability r and even groups with probability (1−z)r. With randomly assigned packets both stay connected with probability rW(p). The two policies maintain the same expected number of connected groups **at the same starting mixture**.

    local(p)    = p[r+(1−r)/2] + (1−p)[1−(1−z)r]/2
    shuffled(p) = prW(p) + [1−rW(p)]/2
    local(p) − shuffled(p) = rzp(1−p).

The shuffled population stays balanced from p = 1/2. The local update multiplies distance from its fixed point by r(1−z/2), strictly below one. Its fixed point is

    p* = [1−r(1−z)] / [2−r(2−z)].

At the [visitor return cutoff](CYCLE_INHERITANCE.md) a ≈ 0.570448, crossing from a balanced start requires and suffices that 2a−1 < r[a−(1−a)(1−z)]. This follows from the fixed point and contraction. At equality the trajectory approaches the cutoff from below.

| Contact survival s | Connected given capture r | Limiting odd fraction | Higher visitor return |
| --- | ---: | ---: | --- |
| 0.80 | 0.8192 | 0.56445 | One bit |
| 0.81 | 0.83436 | 0.57063 | Timing |
| 0.90 | 0.9477 | 0.68588 | Timing |

The returns vary continuously. Only their ranking switches. As a separate example, at **group** retention r = 0.90 the first crossing occurs on replacement seven. A charge of 0.7% of captured material still leaves more usable supply at equilibrium than free mixing. A charge of 0.8% does not. This price comparison holds r fixed and leaves the relation between expenditure and contact survival open.

**Biological interpretation.** The comparison suggests tracking whether material acquired by a group stays with that group through turnover. Total material alone misses this association. The model assumes local retention, a focal component, a source of replacement parts and copying of retained offsets. It does not explain the chemical origin of adhesion, growth or reproduction.

[Lean](../lean/mathlib/Unification/Signalling/CaptureBond.lean) checks the supply comparison, update identities, contraction formula, crossing bounds and cost examples. The connectivity count and symmetry argument above connect the graph to the update. The [exact replay](../checks/verify_capture_bond.py) traverses all contact masks and follows the 16 arrangements under local replacement, with matched one-step controls.

    (cd lean/mathlib && lake build Unification.Signalling.CaptureBond)
    python3 -B checks/verify_capture_bond.py
