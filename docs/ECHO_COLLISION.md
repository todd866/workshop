# Can a receiver tell that its memory has been replaced?

A phase register can lose its reference through a reversible exchange. A separate signal reporting the exchange can help the receiver recover. In the model below, always restarting on that signal helps at low collision rates and can hurt at high rates.

## A register and its surroundings

Use five degenerate labels and a fresh independent uniform bath register at each contact. With probability f exchange the two labels. Otherwise leave them alone. The operation is its own inverse given the control and both outputs. On exchange, the outgoing bath holds the original phase. The receiver sees a phase drawn from the bath. No function of that phase alone reports every exchange correctly, since the two inputs can agree.

A local probability p becomes (1−f)p + f/5. Differences shrink by 1−f per contact in the absence of intervening writes. This classical random swap takes inspiration from [Ziman and colleagues on system and reservoir interactions](https://journals.aps.org/pra/abstract/10.1103/PhysRevA.65.042105). The model has no quantum coherence. It supplies a fresh bath and the control law. The reversible exchange says nothing by itself about the cost of preparing, monitoring or resetting those systems.

## What the receiver does

Use the [nine-interval confirmation rule](ECHO_UPKEEP.md). After withdrawal, twelve units update for 36 ticks. A single three-read vote can replace one of the single-read copies. Until two consecutive samples agree the receiver tracks its most recent sample. Thereafter it votes on the first mismatch. If unused it votes at update ten. Success requires the initial leader to lead strictly throughout.

Before each comparison at updates two through nine, the stored phase can exchange with the bath. These are eight opportunities because the first read creates the candidate and the deadline needs no comparison. The confirmation status itself is protected.

* **Silent exchange.** Use the resulting phase and preserve confirmation status.
* **Flagged exchange.** Observe the exchange control and restart the search with the current sample on every exchange, even when the phase happens to agree.

The comparison controller sees all counts before each draw and can distribute its vote budget across runs as in the upkeep study. The receiver spends 38 population reads. Comparing against 40 allows two read equivalents for its entire extra apparatus. The flag has no independently measured price.

| Mean reads available to the competitor | Silent exchange cutoff | Flagged restart cutoff |
|---|---:|---:|
| 38 | 28.4810% | 54.3234% |
| 40 | 5.9292% | 13.4488% |

Below each cutoff the receiver wins across all 37 initially leading mixtures up to rival permutation. The first loss of that guarantee always comes from twelve identical initial labels. The percentages describe swap probabilities per contact. The stored label changes on only four fifths of swaps.

At f = 10%, restarting improves all 37 mixtures. At f = 50% it improves 29. At f = 90% it improves only two. With frequent resets the receiver rarely completes confirmation before the deadline. At 100% it votes at the deadline exactly. A receiver free to ignore the flag can always reproduce the silent policy. The penalty belongs to compulsory restart.

## Verification

[Lean](../lean/mathlib/Unification/Signalling/EchoCollision.lean) checks reversibility, transfer, the observation obstruction and the marginal channel algebra. The [exact calculation](../checks/verify_echo_collision.py) propagates the success score conditional on k swaps among eight opportunities, averaging over their positions. Unused contacts after the vote are integrated out. For each starting mixture subtract the comparison score from each conditional score to obtain coefficients bₖ. The margin is

    Σ choose(8,k) bₖ fᵏ (1−f)⁸⁻ᵏ.

The checker verifies positive and negative endpoints and one sign change in coefficient order for every comparison. Divide by (1−f)⁸ and put x = f/(1−f). Dividing again by x to the power of the first negative index makes the positive terms strictly decreasing and the negative terms nonincreasing. Hence the crossing is unique. Rational bisection brackets each root within 0.0000001 before taking the minimum. This argument does not assume monotone survival.

Run `python3 -B checks/verify_echo_collision.py` and, from lean/mathlib, `lake build Unification.Signalling.EchoCollision`.

**Biological thesis.** A signal that a reference has become unreliable could support local maintenance even without identifying the lost reference. Comparing identical disturbances with and without a warning would separate detection from restoration. No particular cell mechanism is assumed.
