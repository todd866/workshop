# Can private delays guide a population towards recovery?

A [schedule with minimum waiting and full recovery](TRANSFER_RECOVERY.md) exists. Finding it by following personal incentives is harder. In two 115-user trials even the best available individual improvement eventually left the population stranded.

## Who feels the overload?

Assume equal expected queue priority. On a cue with a requests, each user pays a−1 in units of twice the expected wait. When a pair of distinct cues calls on more than 29 users twice, everyone called twice waits for a backup service to start. Charge each of them the same extra delay p, a positive integer. This shared delay matters. If only the users denied service pay, their expected penalty under random rationing would depend on the fraction denied.

Compare schedules over one visit to every cue and one exposure to every distinct cue pair. A user moves one request, keeping the other 57. Define

    F = total ordinary waiting + p × sum over cue pairs of max(0, repeat load − 29).

A user's change in personal cost equals the change in F. For ordinary waiting this is the [congestion identity](TRANSFER_CONGESTION.md). For recovery, joining a pair adds one unit of excess exactly when at least 29 others already use it. Leaving reverses the change. Pairs unchanged by the move cancel. The user needs a comparison of its own two costs, which may require trial access or observations of alternative queues.

F is a potential for decisions. Total backup delay would charge every affected participant. The minimum of F is 188,442 at every positive p because the two targets can be attained together. Thus the [42-schedule lower bound](TRANSFER_RECOVERY.md) applies to every global minimum without a separate reward for diversity.

## What strict improvement misses

With p = 1 we checked all 386,860 individual swaps at each step and took a largest strict improvement, randomising the order of users for ties. This global search for the best proposal is a diagnostic. At each endpoint no individual could strictly improve by a single swap.

| Start | Accepted moves | Waiting | Total excess |
|---|---:|---:|---:|
| Pairwise-independent design | 55 | 188,457 | 2 |
| Diverse congestion minimum | 533 | 188,442 | 2,335 |
| Protected construction | 0 | 188,442 | 0 |

## Occasional costly changes

Pick a user, a requested cue and an unused cue uniformly. Accept every improvement and tie. Accept a personal cost increase d with probability 1/qᵈ for integer q > 1. These proposals are symmetric. By the [Metropolis argument](https://www.uni-ulm.de/fileadmin/website_uni_ulm/mawi.inst.110/lehre/ss15/StochasticSimulation/Lecture_Notes.pdf#page=44), stationary weights are proportional to q raised to the power −F. Any schedule can be transformed into any other by swaps, and a rejected increase provides a self-loop. In this finite chain all states are eventually reachable, and stationary mass concentrates on the minima as q grows. That gives no useful time guarantee. A finite q also allows departures from the optimum.

For a smaller analogue we used seven users, four requests each on eight cues and capacity two. The target was waiting 36 and zero excess. All users started alike. Each rule had 20 seeded trials of up to 10,000 random swap proposals.

| Acceptance rule | Trials reaching target | First hit range among successes |
|---|---:|---:|
| Strict improvements | 16/20 | 40–602 |
| Improvements and ties | 20/20 | 36–116 |
| q = 4 | 20/20 | 33–181 |
| q = 16 | 20/20 | 22–171 |
| q = 64 | 20/20 | 22–135 |

These are first visits. The trials give no evidence that accepting costly moves was necessary. The neutral control also reached the target in all 20 runs.

In a separate 115-user check, we resumed the trapped design with 200,000 random draws of a user and two cue indices, skipping invalid swaps. There were 170 accepted ties and no strict gains. Waiting fell from 188,457 to 188,453 while total excess rose from 2 to 6. A constant score can hide worsening recovery. This single run does not prove escape is impossible.

The [trade calculation](TRANSFER_TRADE.md) tests whether exchanging requests can escape a local minimum and who pays.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferIncentives.lean) checks the private cost identity given the changed pair lists, the minimum criterion and the power arithmetic for balance and suppression. The finite-chain argument is on paper. The [simulation](../checks/verify_transfer_incentives.py) recomputes the score after every accepted swap. Use `python3 -B checks/verify_transfer_incentives.py` for all runs, adding `--small` for just the seven-user experiment after fixture checks or `--escape` to include the trapped design and its follow-up. Run `lake env lean Unification/Signalling/TransferIncentives.lean` in `lean/mathlib` with the import built.

**Thesis.** Shared bottlenecks can make a private experience informative about population consequences. The example assumes that all affected users share the backup delay and can compare their costs. It leaves the acquisition, precision and energetic price of those comparisons open.
