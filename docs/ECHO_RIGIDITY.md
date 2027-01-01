# Can a useful warning last too long?

Yes in this population, even with free storage. A [report from a paid exchange](ECHO_REPORT_WINDOW.md) restricts entry from six newcomers to two. At least 3 million generations of retention over a horizon of at least 3 million give fewer than 4.395 expected combined carrier-generations per thousand generations. Seven generations of retention give more than 4.400. Permanent retention loses to seven already for horizons of at least 1.5 million.

These are sufficient bounds. They leave a wide gap between the last certified gain over fixed schedules at 24 and the long windows ruled out here. The comparison concerns average abundance from the passive start. It gives neither the optimal memory length nor the first length at which performance falls.

## Why a long window closes the boundary

Keep the [same population](ECHO_RESIDENCE.md) of 100, balanced arrivals, expected reproductive weights and one fresh sampled encounter per reader each generation. Divide time into blocks as long as the memory, allowing a shorter last block. A single report anywhere in a block rules out every subsequent six-arrival decision in that block. This also holds for permanent memory with one block.

A block may inherit restrictions. Until the first decision free of earlier restrictions, it spends no six-arrival decisions. From that point until a report, every silent step admits six. The expected number of these steps is at most 18,000, uniformly over the starting population. Here is a backward induction for any remaining block length.

* With no combined reader, let H be the [first-birth potential](ECHO_ARRIVALS.md) divided by its lower drift for six balanced arrivals. Set H to zero whenever a combined reader exists. Across all 5,151 absent states, H lies between zero and 10,688 and decreases in expectation by at least one on a six-arrival step. Thus one step plus the expected continuation is at most 7,312 + H if the continuation satisfies the same bound.
* With a combined reader, a report ends spending for the block. The probability of silence is below 0.406. Even allowing a complete restart after a miss, the expected cost is at most 0.406 × (1 + 18,000) < 7,312.
* Zero remaining decisions cost zero. Both bounds are at most 18,000. Waiting for inherited restrictions to expire preserves that uniform cap.

## From decisions to abundance

Use the [boundary potential](ECHO_BOUNDARY.md) for the upper bound with two arrivals. Its initial value is zero and the terminal value is nonnegative. Switching from two to six increases expected next potential by at most

    4 [u + 2v − 2 min(0, u − 46v)] < 0.008834.

This follows by dropping the nonpositive product and combined-birth terms and bounding the sum of selected trait frequencies by two. Summing the drift gives average abundance at most 0.004288 plus 0.008834 times the expected fraction of six-arrival decisions. For memory n and horizon T that fraction is at most 18,000 (1/n + 1/T), or 18,000/T for permanent retention. Both stated comparisons use a fraction at most 0.012.

[Lean](../lean/mathlib/Unification/Signalling/EchoRigidity.lean) checks blocking after a report, the induction inequalities and final arithmetic. The probability argument and block partition are given here. The [exact checker](../checks/verify_echo_rigidity.py) recomputes the birth certificate, coefficients and comparison and tests all 10,922 histories for blocks of length one through seven with inherited reports.

Run `python3 -B checks/verify_echo_rigidity.py` at the root and `lake build Unification.Signalling.EchoRigidity` in `lean/mathlib`.

**Thesis.** A protective rule can persist after its original beneficiaries disappear. Restricting entry leaves more room for descendants but reduces opportunities to assemble the combination again. This example assumes a boundary able to gather reports and set admissions. It does not derive the evolution of that ability or establish a biological timescale.
