# Can local phase comparisons select a hidden source pattern?

Three local comparisons generate the two sharing laws in [Hidden source groups](ECHO_HIDDEN_GROUPS.md). In a population rewarded only for correct decisions, changing how the reader treats unfinished signals can reverse which law spreads. The advantage over a broken loop is small and sensitive to mutation.

## From independent phases to a joint constraint

At the start of one trial three oscillators have independent uniform phases. Read which half-turn each occupies at a common instant, giving fair bits x, y and z. Independent rotations at arbitrary frequencies preserve this starting law at any fixed sampling time. Each contact carries an inherited polarity a, b or c. A contact shares a source between its two readers exactly when its two phase bits differ, with that convention inverted for polarity one. The three switches are

    x XOR y XOR a,   y XOR z XOR b,   z XOR x XOR c.

Each phase occurs twice. The parity of the three switches therefore equals that of the polarities. For either choice of x, the first two switches determine y and z uniquely. Thus each compatible pattern has probability 1/4. No contact queries the third oscillator or computes a global parity. The comparison can toggle a register reversibly if its inputs remain available. Making two readers consult one source is an additional routing assumption.

Replace the last x with an independent fair bit. This open chain yields each of the eight patterns with probability 1/8, regardless of its polarities. Both arrangements use three contacts. In each arrangement an average of 1.5 pairs share a source. Even the joint histories of any five of the six readers agree in law across the two closed classes and the open control, conditional on the target. This statement concerns reader inputs before selection.

The construction is related to the [closed clock route](../checks/shared-clocks/CLOCK_LOOPS.md) and [selection on contact timing](../checks/shared-clocks/KIT_LOOM.md). Here the observable is a decision made from paired information sources. The model supplies the triangle, local comparison, phase sampling and routing. No frequency locking, emergence of the wiring or persistent sampling independence along one trajectory is assumed as a result.

## Selection by the decision alone

Each lineage receives one trial with a fresh equally likely target A or B, fresh phases and the six-reader [pulse protocol](ECHO_RESIDUAL.md). Let n be the number of observations per reader and P the total emitted pulses. Predict A when 2P + j reaches floor(143 × 6n/125) + 1. Compare j = 0, which discards outstanding bits, with j = 3, which assigns half a unit per reader. Neither requests the bits. Expected reproduction is proportional to the probability of a correct answer. This is an assumed mapping from performance to success.

| n | j | Even accuracy | Odd accuracy | Favoured class |
|---:|---:|---:|---:|---|
| 12 | 0 | 0.713298 | 0.713963 | Odd |
| 12 | 3 | 0.726193 | 0.725089 | Even |
| 28 | 0 | 0.814111 | 0.812831 | Even |
| 28 | 3 | 0.821763 | 0.821162 | Even |
| 44 | 0 | 0.870724 | 0.870936 | Odd |
| 44 | 3 | 0.875760 | 0.875442 | Even |

The comparison holds the reader fixed within each contest. Write the two accuracies as M+d and M−d. The open control scores M. With an initially uniform population of polarities, the closed population also starts at M. After selection the even fraction becomes (M+d)/(2M). Uniformity within each class persists by symmetry, so individual polarities and all pairs stay uniform even as the joint relationship changes.

## Mutation and the cost of closing the loop

Each offspring independently flips each inherited polarity with probability e in [0,1/2]. The chance of changing class is u = [1−(1−2e)³]/2. After reproduction the two counts evolve in expectation by the matrix

    [(1−u)(M+d)      u(M−d)]
    [    u(M+d)  (1−u)(M−d)].

Its larger eigenvalue is

    λ = (1−u)M + √[(uM)² + (1−2u)d²].

For a mixed founding population this is the asymptotic multiplication factor. For positive mutation the matrix is positive and the smaller eigenvalue has strictly smaller magnitude. Without mutation both classes must be available for selection to favour the better one. If d ≠ 0 and e < 1/2, λ exceeds M. At complete randomisation the advantage disappears. For fixed u > 0 the excess equals (1−2u)d² divided by the sum of the square root and uM. Mutation makes small differences count quadratically.

A fractional overhead f on all closed offspring is affordable exactly when (1−f)λ > M. At 44 observations the break-even overheads in parts per million are

| Reader | No mutation | 0.01% per link | 1% per link |
|---|---:|---:|---:|
| Discard bits | 121.65 | 23.72 | 0.237 |
| Add three | 181.43 | 50.59 | 0.527 |

**Thesis.** A population can select a relationship between sources that none of its individual readers can identify. Its value depends on the receiver and on inheritance. The calculation concerns expected lineage sizes. Drift, the cost of generating phases and a physical mechanism of inheritance remain outside it. The overhead is a reduction in offspring, with no conversion to heat.

## Checks

[Lean](../lean/mathlib/Unification/Signalling/EchoLoop.lean) verifies local cancellation and reconstruction, the reversible toggle, the mutation contrast using the existing product lemma, and the characteristic polynomial and selection identities. The probabilistic and growth arguments are on paper. Run `lake build Unification.Signalling.EchoLoop` from `lean/mathlib`.

The [exact calculation](../checks/verify_echo_loop.py) checks all phase-bit and polarity combinations with both wirings. It reuses the six-reader distribution at lengths 1, 4, 12, 28 and 44, checks the direction reversal at 44 and brackets the overhead by 52 rational bisections. Run `python3 -B checks/verify_echo_loop.py` from the repository root.
