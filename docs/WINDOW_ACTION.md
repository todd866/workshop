# Can four competitors reverse which reader earns more?

Yes, in a model where visitors choose both when to arrive and what to do. Two populations can agree on every observation of any three competitors and still reverse which reader earns more. The difference comes from sharing a finite supply.

## One bit for two decisions

As in [the window model](ROUTE_CHOICE.md), two fair independent signs u and v determine the vacant window −uv. Now an action must also match u. The four pairs (vacant window, required action) are equally likely. Visitors commit before arrival. They cannot see the crowd or revise their action afterwards.

The vacant window pays +6 for the right action and −6 for the wrong one. In the other window, K of four competitors arrive. The visitor gets the same signed amount divided by K+1. Competitor arrivals are independent of the two signs. Write L for the expected value of 6/(K+1).

Give the simpler visitor perfect knowledge of both signs and let it send one bit to its actuator. It can choose any two commands. Each can hit only one of the four targets exactly. All other outcomes pay at most L. Thus mean receipts are at most (6+L)/2. Visiting at a fixed time and sending u attains the bound. Subtract the earlier upkeep of 4.

The timing reader can use the invariant product to choose the vacant window regardless of delay. It uses its noisy memory to recover u. We use the same error rate, reset costs and operating bill as in [reader competition](READER_COMPETITION.md). One signed payoff of size 6 replaces two equally affected payoffs of size 3. The resulting net is 375/14276. We assume the reader can issue both commands within that bill. A cheaper two-bit actuator with perfect information would beat it.

## Two populations indistinguishable in triples

With probability 9/25 choose three competitors uniformly to attend. Otherwise choose uniformly from the eight four-bit patterns of a specified parity. Change only that parity between populations. If any one competitor is hidden, every assignment of the other three has one completion of each parity. The common component is identical too, so every proper marginal agrees.

| Parity component | L | Best one-bit net | Timing net | Higher return |
| --- | ---: | ---: | ---: | --- |
| Even | 2.076 | 0.038 | 0.02627 | One bit |
| Odd | 1.980 | −0.010 | 0.02627 | Timing |

The even law sometimes leaves both windows empty. These uncontested visits are valuable enough to change the ranking. Replacing the sharing rule by a linear function of K would erase the difference because the mean count is identical. More generally any sum of terms involving at most three arrival indicators has the same expectation under both laws.

Mixing the even law with weight p and the odd law with weight 1−p puts the crossover at p = 8090/10707. Neither the measured triples nor the timing reader's accuracy change anywhere along this curve.

**Biological interpretation.** When testing whether a more elaborate response pays, count how often all competitors are absent together and measure how returns vary with crowd size. In this example the reader never measures the four-way relationship. It changes the value of a simpler alternative. The laws are constructed, and these are operating returns for visitors against a fixed population. The calculation leaves the origin of the arrival patterns and the costs of building each actuator open.

[Lean](../lean/mathlib/Unification/Signalling/WindowAction.lean) checks the optimal one-bit bound and witness, normalization, hidden-bit sums, reversal and crossing. The [exact replay](../checks/verify_window_action.py) checks all observation masks and all 256 encoder and decoder combinations under each law.

    (cd lean/mathlib && lake build Unification.Signalling.WindowAction)
    python3 -B checks/verify_window_action.py
