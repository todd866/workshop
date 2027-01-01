# When does a receiver need a second oscillation?

For exact, equally spaced samples of a sum of two nonzero real harmonic sequences with distinct sampled coefficients, six consecutive observations always exclude every single-mode explanation. Five can fail. Eight suffice to forecast the mixture without separating its sources. These are sample counts for this observation model. Extra sensory channels can change them.

## A sharp detection boundary

Use the [single-mode recurrence](ECHO_LEARNING.md). At each interior sample X, record S, the sum of its immediate neighbours. A single mode has S = qX. For any two rows the determinant D = X₁S₂ − X₂S₁ then vanishes.

In a mixture write the two contributions at a reference row as a,b and at another row as u,v. Then D = (r−q)(av−bu). Hold the reference fixed. Over three consecutive comparison rows the sum of the outer determinants minus q times the middle determinant is (r−q)²av, using v at the middle row.

Six samples give four interior rows. Choose the reference where a is nonzero and the middle comparison row where v is nonzero among the two central rows. Both choices exist because two consecutive zeros force a mode to vanish everywhere. The reference may overlap the comparison rows. At least one determinant must be nonzero.

For sharpness, add the five-sample sequences (−q,−1,0,1,q) and (−r,−1,0,1,r). Their sum matches a single mode with coefficient (q+r)/2. At sample six the true sum exceeds that forecast by (q−r)²/2. Nearby modes can hide below any fixed positive measurement tolerance on this window.

## Forecast without identifying the sources

Eight samples leave four centres with two neighbours on each side. Let U be the sum of the samples two steps away plus twice X. Applying the neighbour sum twice gives U = (q+r)S − qrX. The six-sample argument on the inner six samples provides two independent rows. Solving for q+r and qr gives the fourth-order recurrence, hence every future sample. This is a sufficient window. No minimality claim is made for forecasting.

## Bounded readout error

If each sample has absolute error at most e and M is the largest observed magnitude, each of the four products in D changes by at most 2Me+e². An observed |D| above 8Me+4e² excludes a single exact mode plus such errors. A smaller value is inconclusive. A changing frequency or other model mismatch could also trigger the test.

The [exact checks](../checks/verify_echo_resolution.py) found 12 five-sample misses in 1,344 distinct-coefficient cases. Six samples detected all of them. Eight samples predicted the next eight exactly for every case. For the error check both sequences start at (0,1), q = 0, r equals the gap. Counts cover all 64 endpoint sign patterns, without a probability model.

| Absolute error | Gap 0 | Gap ¼ | Gap ½ | Gap 1 |
|---|---:|---:|---:|---:|
| 0.01 | 0 | 10 | 64 | 64 |
| 0.05 | 0 | 0 | 0 | 64 |

## Biological interpretation

[Work on freely behaving electric fish](https://www.sciencedirect.com/science/article/pii/S0896627323003926) examines how motor commands and delayed sensory information support state-dependent cancellation. It motivates comparing a receiver with access to a motor cue against one given only the mixed signal. The fish study does not establish the harmonic assumptions or sample counts.

**Thesis.** A receiver could spend resources on a richer internal model only when its current prediction fails beyond measurement error. The same evidence could justify a second recurrent mode or a switch of context. The diagnostic alone cannot choose between them, and the cost of running it must also enter a resource comparison.

[Lean](../lean/mathlib/Unification/Signalling/EchoResolution.lean) checks the determinant identities, the algebra behind the five-sample example, the recurrence coefficients and elimination. The window arguments and error bound are on paper. See the [earlier note](ECHO_LEARNING.md) for related Prony methods.

    (cd lean/mathlib && lake build Unification.Signalling.EchoResolution)
    python3 -B checks/verify_echo_resolution.py
