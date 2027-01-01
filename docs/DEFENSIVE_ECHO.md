# Can a defence keep producing the pattern it once cancelled?

**Thesis.** A system may protect its own activity by predicting a disturbance. A risk arises if the apparatus that generates the prediction can also supply the evidence used to renew it. The test is to remove the disturbance and ask what continues to drive the response.

## A population model

Let w be one component of a predictable waveform at the current step. An active unit carries a phase-matched template. With fraction m active, the population applies a correction −mw. In the presence of the disturbance, the residual is (1−m)w. After withdrawal, the same correction produces −mw on its own. This is an inverted copy of the waveform. It can affect subsequent output while the underlying protected activity remains unspecified.

The model supplies the template and its continued phase advance. It describes cancellation at the output. It does not derive the template or prove that a protected oscillator avoids phase locking.

During exposure recruit fraction a of the inactive units each step. After withdrawal, refresh fraction a of the population using three independent reports of template activity. A report samples an active unit and gets through with probability p = cm, where c is transmission reliability. At least two reports must agree. The resulting mean-field update is

    V(p) = p³ + 3p²(1−p)
    m′ = (1−a)m + a V(cm).

The feedback comes from the active template before the minus sign is applied. If the reports instead track only external input, activity decays after withdrawal. One internal report gives m′ = (1−a+ac)m and also decays for c < 1. The three-report rule changes the result.

## Where persistence begins

For 0 < a ≤ 1 and 0 ≤ c ≤ 1 the drift satisfies

    8(m′−m) = am [9c−8−c(4cm−3)²].

Below c = 8/9 every positive fraction declines to zero. At equality there is a double root at 27/32. Above it two positive fixed points appear. The lower one is a threshold, the upper one attracts states above that threshold. This follows by solving the quadratic and using monotonicity of the update to prevent crossing a fixed point. Bounded monotone sequences converge and continuity makes the limit a fixed point.

At c = 0.9 the roots are 20/27 and 25/27. Starting empty and recruiting half the inactive units per exposure step, one step leaves m = 1/2, which fades. Two leave m = 3/4, which grows towards 25/27 even with no more input.

## What changes with finitely many units?

Resample N independent units from the updated fraction each step. The table gives the probability of exceeding 20/27 at step 100 after withdrawal, with a = 0.5 and c = 0.9.

| Units | One exposure step | Two | Four |
| ---: | ---: | ---: | ---: |
| 16 | 5.70% | 16.90% | 25.06% |
| 64 | 1.71% | 30.48% | 53.09% |
| 256 | 0.0072% | 50.38% | 93.70% |

In this finite model zero is absorbing. Every nonzero state has a positive chance to reach zero on the next draw at these parameters. The minimum of those probabilities is positive for fixed N, so eventual extinction has probability one.

[Electric fish use predictive cancellation](https://pubmed.ncbi.nlm.nih.gov/11502396/). That observation motivates the subtraction in the model. The feedback rule and its interpretation as a defence remain hypotheses. The calculation makes no clinical claim.

[Lean](../lean/mathlib/Unification/Signalling/DefensiveEcho.lean) verifies cancellation, the drift and root identities, monotonicity of the vote and strict decline below threshold. The convergence and extinction arguments are on paper. The [replay](../checks/verify_defensive_echo.py) propagates binomial state probabilities with integer lower bounds. Total omitted probability is below 10⁻¹⁵.

    (cd lean/mathlib && lake build Unification.Signalling.DefensiveEcho)
    python3 -B checks/verify_defensive_echo.py
