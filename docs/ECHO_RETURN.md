# When does remembering a second oscillation pay?

The [two-mode test](ECHO_RESOLUTION.md) tells a receiver when a single harmonic cannot explain its observations. A separate question is whether a longer history improves future decisions enough to cover its cost.

## A signal with an unavoidable short-memory error

Sum two unit cosines with angular increments π/3 and 2π/3, the opposite recurrence coefficients 1 and −1. The sequence repeats (2,0,−1,0,−1,0). Predict the clean next value at a uniformly random phase from recent samples alone. There is no external clock, extra state or phase cue. We compare readers with known statistics, leaving the cost of fitting them as a parameter.

The last three observations (0,−1,0) precede both 2 and −1. Any prediction z on that history incurs combined squared loss [9+(2z−1)²]/2. With six phases the average loss is at least 3/4, even for a nonlinear reader. Predicting minus half the second lag attains it without noise. The fourth lag resolves the ambiguity. The exact prediction is minus the sum of lags two and four.

## How noise changes the return

Each past observation receives independent zero-mean error of variance v, independent of phase. Write V = 1+v. Averaging over the six phases gives signal variance 1, lag-one and lag-three covariance zero and lag-two and lag-four covariance −1/2. For a linear forecast with weights −a,−b,−c,−d on lags one through four the mean squared loss is

    1 + V(a²+b²+c²+d²) − ac − bd − b − d.

Completing squares gives a short reader with b = 1/(2V) and a long reader with b = d = 1/(2V−1). All other weights vanish. The short optimum also holds with a third lag since V(a²+c²)−ac is nonnegative. Using the noiseless coefficients unchanged gives loss 2v.

| Error SD | Best two-lag linear | Unmodified four-lag | Best four-lag linear | First profitable use count |
|---:|---:|---:|---:|---:|
| 0 | 3/4 | 0 | 0 | 4 |
| 1/2 | 4/5 | 1/2 | 1/3 | 6 |
| 3/4 | 21/25 | 9/8 | 9/17 | 10 |
| 1 | 7/8 | 2 | 2/3 | 19 |
| 2 | 19/20 | 8 | 8/9 | Never |
| 3 | 39/40 | 18 | 18/19 | Never |

The last column compares optimised linear readers. Let k be the resource value of avoiding one unit of squared error, F the added setup cost, h the extra cost per forecast and n the number of uses. The longer reader earns a positive expected balance exactly when

    n k (2V+1) > 4V(2V−1)(F+n h).

The example takes k = 1, F = 2, h = 1/10. Repeated uses can cover setup only when the per-use gain exceeds upkeep. The costs and valuation are illustrative. A physical efficiency claim would require an independent measurement of each. No conversion from squared error to heat is implied.

## Equal noise variance can reverse the decision

Allow an arbitrary reader of a fixed window. Under squared loss, predicting the mean target among histories with the same observation minimises risk by completing the square. Give each sample an error of +K or −K with probability 1/(2K²) each, otherwise zero. All these channels have unit variance. Exact enumeration gives the following risks.

| K | Three observations | Four observations | Loss saved |
|---:|---:|---:|---:|
| 1 | 0.750 | 0 | 0.750 |
| 2 | 0.750 | 0 | 0.750 |
| 3 | 0.807 | 0.293 | 0.514 |
| 4 | 0.750 | 0 | 0.750 |

With k = 1, F = 2 and h = 0.6 for both channels, the fourth observation pays after 14 uses at K = 4 and never at K = 3. At K = 3 an unchanged 2 can look like −1 shifted by +3. At K = 4 the possible readings for each clean value are disjoint. This depends on discrete support and exact readout. The comparison holds incremental implementation costs fixed across channels. A nonlinear lookup may itself cost more than a linear filter.

**Thesis.** For a predictive defence, the value of added memory depends on which environmental histories the sensing process confuses. A separate clock or another sensory cue could remove the ambiguity more cheaply. The model compares access to lags and does not establish a minimum number of cells or a unique physical implementation.

[Lean](../lean/mathlib/Unification/Signalling/EchoReturn.lean) checks the collision identity, square decompositions, literal replay loss and cleared balance equation. The phase averages, minimisation and inequality interpretation are on paper. [Exact checks](../checks/verify_echo_return.py) enumerate independent sign errors for the linear comparison and group identical readings for the nonlinear comparison.

    (cd lean/mathlib && lake build Unification.Signalling.EchoReturn)
    python3 -B checks/verify_echo_return.py
