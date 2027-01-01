# Can temporary instability open a lasting route to a better code?

In the [partner choice model](READER_PATHS.md), raising the environmental switching probability from 1% to 4% opens four profitable changes to a previously trapped rule. After any one of them, returning to 1% leads to the best response table along every path of strictly improving single edits. Holding memory fixed during the excursion prevents that first step.

## What changes and what returns?

Begin with the positive convention and a reader that raises its flag only when all four deliveries fail. At home the environment switches with probability 0.01 per transfer. At the optimal mean retention of about 20,911 transfers no response edit pays.

1. Raise the switching probability h to a value at most 0.5. Retune the same reader to its optimal memory length for h.
2. Allow one strictly improving table edit, scored at that length. If none pays, keep the table.
3. Restore the original switching rate. Retune memory for the inherited table. Continue accepting profitable one-entry edits, retuning after each acceptance, until none pays.

The game uses [stationary histories conditional on a shared present](SWITCHING_READER.md). This assumes each stage lasts long enough for equilibration and for the stipulated edit opportunity. It does not give the probability of fixation during a brief disturbance. The partner mean stays positive and all changes in retention are free.

## Three openings

Each row gives the unique threshold above which additional edits become profitable. The slots follow the two routes in order ABAB. A failure is a one. Only additions of words with an even failure count can improve the positive singleton.

| Switch probability bracket | Additional accepted patterns | Terminal rule back at 1% |
| --- | --- | --- |
| (0.039483897701, 0.039483897702) | 0011, 0110, 1001, 1100 | Two or four failures |
| (0.046994060639, 0.046994060640) | 0101, 1010 | Two or four failures |
| (0.499999766604, 0.499999766605) | 0000 | Even failure count, including zero |

At exact equality the new edit is neutral and excluded. Earlier options remain available. The final row adds a possible worse outcome. If the all-success word is accepted first, the population ends at an even-parity rule that scores below the original singleton at home. The six two-failure additions instead lead to a rule with over four times the original contrast. The [search](../checks/verify_reader_excursion.py) follows every profitable continuation for each first edit. It does not assign probabilities to these paths.

## Why the thresholds are unique

Let a,b be the singleton hit probabilities in the two laws. At its interior optimum L = 1+z, the [retention formula](SWITCHING_READER.md#the-optimum) gives h = U/V, where

    U = (1−a)(1−b) − abL²
    V = 2(1−a)(1−b) + (a+b−2ab)L².

For a table with hit probabilities p,q multiply the denominator of its contrast L(q−p)/denom by V. The result is

    F(p,q) = V[1+(p+q)z+pqz²] + U[(2−p−q)z+(p+q−2pq)z²].

Every candidate in the table doubles the singleton numerator. It wins when 2F(a,b)−F(p,q) is positive. The exact replay verifies coefficient signs +,+,−,−,− in ascending order for all seven candidates. Divide by z > 0. The resulting function decreases strictly with z, which itself decreases with h until L reaches one. The endpoint tests bracket each sign change while the optimum is interior. Once L = 1 all seven changes improve the score because each doubles the positive contrast.

## Control with unchanged retention

At fixed L the cross-multiplied margin is affine in h. At 0.01 all edits fail the [previous test](READER_PATHS.md). At h = 1/2 the contrast denominator after cancelling L is 1+(L−1)(p+q)/2. For every candidate the replay checks 20910[p+q−2(a+b)] > 2, and the home optimum exceeds 20911. Thus the margin remains negative at 1/2 and cannot become positive between the endpoints.

[Lean](../lean/mathlib/Unification/Signalling/ReaderExcursion.lean) checks the elimination identities, monotonicity after division and affine bound. The polynomial coefficients, threshold brackets and paths are checked by exact arithmetic. The reduction and interpretation are on paper.

    (cd lean/mathlib && lake build Unification.Signalling.ReaderExcursion)
    python3 -B checks/verify_reader_paths.py
    python3 -B checks/verify_reader_excursion.py
