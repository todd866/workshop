# Can a defence learn a waveform and still let it go?

A population can keep recruiting the same fraction of its members while losing the signal they once tracked. This separates the persistence of a response mechanism from the persistence of its content.

## Learn one mode

Suppose four exact, equally spaced real samples x, y, z, w follow a single harmonic recurrence with unknown coefficient q. Each new sample equals q times the latest sample minus the previous one. For a sinusoid q is twice the cosine of the phase increment. Multiplying the two recurrence equations by their middle samples and adding gives

    q = [y(x+z) + z(y+w)] / (y²+z²).

If both middle samples vanish, the entire trace is silent. Otherwise the last pair and q predict every later sample by induction. Three samples can fail. Both q = 0 and q = 1 begin with (1, 0, −1) but predict 0 and −1 respectively. This identifies sampled motion only. Aliased continuous frequencies remain indistinguishable.

This is a special case of classical recurrence fitting. See [Potts and Tasche on Prony methods](https://www.sciencedirect.com/science/article/pii/S0165168409004757). Here the observer is given the model class and fitting operation. A cellular implementation, a learned choice of model and robustness near silence remain open.

## What drives the next correction?

After the input stops, suppose a reader gives weight b to the entire predicted pair and the remaining weight to a silent reference. It advances (x,y) to b(y,qy−x). For |q| < 2 the positive quadratic measure E = x²+y²−qxy tracks the size of the internal oscillation. It has no assigned physical energy units. Every step multiplies E by b², so over time the multipliers compound.

The [population model](DEFENSIVE_ECHO.md) at reliability 0.9 has a fixed active fraction of 25/27. Compare two readers with exactly that recruitment.

* If each active unit replays at full strength and recruitment only scales the final correction, b = 1 and E stays constant.
* If the active fraction also determines the weight given to replay, b = 25/27 and E falls by a factor of 625/729 per step. After 100 steps about 0.000021% of E remains.

**Thesis.** Measuring how many units stay active cannot settle whether they preserve a specific prediction. After withdrawal, compare recruitment with the amplitude and phase of the original correction. The model assumes the reference is silent from the first update. It does not explain how withdrawal is sensed.

## Checks and limits

[Lean](../lean/mathlib/Unification/Signalling/EchoLearning.lean) checks the fitting identity, silent and ambiguous cases, quadratic identity, arbitrary gain history and the rational fixed-point comparison. Division and the sinusoidal interpretation above are on paper. The [exact replay](../checks/verify_echo_learning.py) tests 720 traces with 16 held-out samples each and four replay weights. Adding the two example modes gives (2,0,−2,−1). The fitted single mode predicts 3/2 next, while the sum gives 1.

    (cd lean/mathlib && lake build Unification.Signalling.EchoLearning)
    python3 -B checks/verify_echo_learning.py
