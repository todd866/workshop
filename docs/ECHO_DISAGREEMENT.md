# Can a population tell when to loosen a defence?

In a changing environment the members can agree because they share a useful cue or because they keep consulting one another. In this five-phase model they can estimate their own accuracy without observing the answer. They must account for how much agreement their own rule produces.

## What the reader sees

Use the [changing target](ECHO_SWITCH.md) with five members, output survival r = 4/5 and independent direct sensing probability s = 1/10. Every other update either copies one member or takes the vote of three distinct members. A rule chooses between these actions from the number of agreeing unordered pairs in the old panel. There are ten pairs. The reader sees the phase counts and knows its own sampling and noise laws. It receives neither the target label nor the switch rate.

Let v be the distribution of the proposed phase from internal consultation alone. The reader can compute its concentration M = Σᵢ vᵢ² from the old counts. Write a = r(1−s), b = rs and u = (1−r)/5. Conditional on the old panel and the new target T, each new member independently reports phase i with probability

    pᵢ = a vᵢ + b 1{i=T} + u.

Let C be the fraction of agreeing pairs of different members after the update. Each pair agrees with probability Σᵢ pᵢ². Expanding that sum gives

    E[C | old panel, T] − a²M − 2ua − 5u² + b² = 2b p_T.

Thus scoring C − a²M ranks rules by expected target agreement when the channel parameters are shared and b > 0. The correction pairs the old proposal with the new observations. In stationary averages the two terms can also be evaluated on the same state distribution. At b = 0 the identity carries no target information. Shared output noise can invalidate the conditional independence assumption.

## Which rule wins?

We considered all thresholds in both directions, including always copying and always voting. Removing rules that give identical transition rows leaves ten. Both the corrected score and a separate calculation with the target visible to the evaluator give the following long-run results.

| Switch probability | Always copy | Always vote | Best threshold rule | Accuracy |
|---:|---:|---:|---|---:|
| 0% | 42.857% | 58.588% | Always vote | 58.588% |
| 10% | 37.297% | 40.508% | Always vote | 40.508% |
| 30% | 31.636% | 31.506% | Vote below four agreeing pairs | 31.982% |
| 50% | 28.767% | 28.472% | Vote below four agreeing pairs | 28.811% |
| 70% | 27.033% | 26.925% | Vote below three agreeing pairs | 27.039% |
| 90% | 25.872% | 25.974% | Always vote | 25.974% |

Raw agreement always chooses voting here. At 30% switching, voting produces 50.40% pair agreement versus 36.48% for copying while achieving slightly lower accuracy. The winning rule stops amplifying consensus when the panel is already concentrated. The gain is small. At 90% switching, ignoring the panel and drawing uniformly on unsensed updates scores 26.4%, beating the entire threshold family.

## Does a finite history suffice?

At 30% switching the best of eleven fixed mixtures on a grid of tenths votes half the time and scores 31.953%. The threshold rule improves this by only 0.029 percentage points. This comparison does not exhaust continuous mixtures.

In a separate simulation, a previously unanimous panel tried three rules in random order for equal blocks. The candidates were copying, voting and voting below four agreeing pairs. After three stable blocks the switch probability changed to 30% and the panel tried the three rules again without resetting its members. Scores were restarted at the supplied block boundaries. Neither scoring method received the target or the hazard. The schedule supplies a chance to reassess and does not discover the change point.

| Rounds per rule | Corrected picks of voting while stable | Corrected picks of the threshold after change | Raw picks of the threshold after change |
|---:|---:|---:|---:|
| 100 | 61/120 | 33/120 | 7/120 |
| 1,000 | 101/120 | 42/120 | 0/120 |
| 10,000 | 120/120 | 56/120 | 0/120 |

**Thesis.** A population may be able to estimate when it reinforces its own behaviour without receiving an explicit error label. The estimate can be too noisy to guide timely adaptation. Here the exploration schedule, action repertoire, count access and calibrated noise model are supplied. A molecular implementation and the cost of exploration remain open.

## Verification

[Lean](../lean/mathlib/Unification/Signalling/EchoDisagreement.lean) checks the five-phase calibration identity, the rule comparison and the zero-sensing simplification. The conditional expectation argument above is on paper. Run `lake build Unification.Signalling.EchoDisagreement` from `lean/mathlib`.

The [check](../checks/verify_echo_disagreement.py) evaluates the identity against the transition rows, then uses the [integer residual method](ECHO_SWITCH.md) for the corrected score, raw agreement and target accuracy. It includes outward rounding for signed rewards. It verifies that the corrected intervals overlap the directly scored bounds and that each winning interval clears its competitors. Finite trial frequencies are simulations with seed 83716. Run `python3 -B checks/verify_echo_disagreement.py` from the repository root.
