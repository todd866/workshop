# Can local comparisons change which reader earns more?

Four competitors each compare two neighbouring phases on a ring. With a little carry-over, reversing one comparison changes which visitor earns more. Every observation of three competitors or fewer has the same distribution in both arrangements. This supplies a local mechanism for the [window and action comparison](WINDOW_ACTION.md) with a different family of arrival laws.

## What each competitor sees

At each tick draw four independent fair binary phases, independently of the preceding tick and of the visitor's task. Each edge reports whether its two endpoints differ, with a fixed local offset that can invert the answer. A competitor attends if its edge reports true now or if its report at the previous tick was true and survives an independent retention trial of probability h. Only the previous report can carry over. Retained attendance cannot itself be retained again.

Choose the first phase freely. Three consecutive reports then determine the next three phases in order. The last report is forced because each phase occurs twice around the ring. The parity of all four reports equals the parity of the offsets. Each compatible report pattern has two preimages. By rotating the starting point, any three reports are independent fair bits. Applying the same independent retention rule to these triples preserves their agreement across the two arrangements.

Cut the ring by replacing its last endpoint with a fifth independent phase. Every four-report pattern now has two preimages for every offset choice. This control removes the difference between arrangements. The model assumes the loop and its offsets. It does not explain how either forms.

## Why an empty crowd matters

Write a = (1−h/2)/2 for the probability a competitor stays away. Any specified j competitors all stay away with probability a^j for j up to three. For all four the probability Z is zero with odd offsets. With even offsets no edge may fire now (probability 1/8). Of the eight possible previous patterns, one had no reports, six had two and one had four. Every previous report must fail to persist. Hence

    Z = (1 + 6(1−h)² + (1−h)⁴)/64.

The visitor receives 6/(1+K) if K competitors attend. Equivalently, randomly order the visitor and four competitors and pay 6 if no attending competitor precedes the visitor. Conditioning on the visitor's position gives mean receipts

    L = (6/5)(1+a+a²+a³+Z).

The best one-bit visitor earns (6+L)/2−4. Its advantage in the even arrangement over the odd one is exactly 3Z/5. The timing reader earns 375/14276 in either arrangement.

| Retention h | One bit, even | One bit, odd | Timing |
| --- | ---: | ---: | ---: |
| 0 | 0.20000 | 0.12500 | 0.02627 |
| 0.30 | 0.04862 | 0.00943 | 0.02627 |
| 1/3 | 0.03380 | −0.00243 | 0.02627 |
| 1 | −0.19375 | −0.20313 | 0.02627 |

Both one-bit returns decrease with retention. Throughout the closed interval from 0.30 to 1/3 the ranking reverses between arrangements. This is a sufficient interval. Outside it the two controls show why neither complexity nor simplicity always pays.

**Biological interpretation.** Shared inputs and local decisions could change the frequency of completely empty intervals. A fourth-order signal in attendance alone need not imply a four-way sensor. For a different mechanism involving threshold neurons, see [Macke and colleagues](https://pubmed.ncbi.nlm.nih.gov/21668265/). The calculations here describe a constructed population with fixed competitors and pooled returns.

[Lean](../lean/mathlib/Unification/Signalling/ArrivalCycle.lean) checks reconstruction, the queue identity for each attendance count, the return difference, monotonicity and the interval. The probability argument connecting those steps is given above. The [exact replay](../checks/verify_arrival_cycle.py) enumerates every offset assignment on the ring and open chain, then evaluates the two-tick laws and all proper marginals at 102 retention values.

    (cd lean/mathlib && lake build Unification.Signalling.ArrivalCycle)
    python3 -B checks/verify_arrival_cycle.py
