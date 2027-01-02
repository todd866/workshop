# When can a receiver afford a record?

At four ticks per use, remembering a vote helps if the chooser pays only on a match. Paying the same fee every trial leaves the chooser worse off. This difference arises even though the information and the voting rules stay the same.

## One payment from the same reserve

Use the [two independent pairs](TRANSFER_MEMORY_VALUE.md) with equal prior probabilities of W and S. Keep every trial. The first focal member is the chooser. If both pairs renew at the same balance, the chooser can select either candidate. On all other paths it searches alone with its own resulting balance, including its pooled share if it renewed. This outside option is an assumption.

The baseline takes the first candidate when matched and pays nothing. A reader prefers a candidate who accepted a tie, breaking equal histories in favour of the first. Debit only the chooser after the first votes and before the next search. The candidate keeps its full balance. Recompute each search from its own reserve and apply the same one-step votes to the new proceeds. A failed vote leaves the chooser with its private proceeds. Score access to a full search after this encounter.

| Fee in ticks | Extra opportunities per million trials, pay on match | Pay every trial |
|---|---:|---:|
| 0 | 107.15 | 107.15 |
| 4 | 106.58 | −809.33 |
| 8 | 32.83 | −982.17 |
| 9.5 | 42.90 | −972.10 |
| 13 | −110.64 | −11,410.28 |

Of eleven possible matched balances, only 207, 209, 222.5 and 264.5 ticks contribute a positive gain at zero fee. The last supplies 83% of it. On the half-tick grid from 0 through 36 the last profitable fees are 12.5 on a match and 3.5 on every trial. The gain can rise locally as the fee rises. In particular, moving from 9 to 9.5 ticks takes a chooser at 207 below the 198 threshold and switches its search policy.

The [carry comparison](TRANSFER_MEMORY_CARRY.md) uses only surplus from earlier exchanges.

## Accounting and verification

At each common balance let t, u and v be the unconditional masses of renewed candidates who accepted a tie (W), gained strictly (W) or gained strictly (S). Only a first strict S and second tied W changes the chosen type. Write H and L for access probabilities with W and S after payment and H₀ and L₀ for the same quantities before payment. The contribution to the change in access is

    tv(H−L) + (t+u+v)[(t+u)(H−H₀) + v(L−L₀)].

Sum over balances and add any change on unmatched paths. [Lean](../lean/mathlib/Unification/Signalling/TransferMemoryBudget.lean) proves the integer identity after clearing denominators and connects it to the earlier premium. The [exact checker](../checks/verify_transfer_memory_budget.py) independently counts ordered pairs, checks the decomposition and tests the signs at all 73 fees.

    python3 -B checks/verify_transfer_memory_budget.py
    cd lean/mathlib
    lake build Unification.Signalling.TransferMemoryBudget

**Thesis.** A public exchange history could support reading on demand where a continuously funded private record would fail. The comparison assumes access to that history and free matching. It does not price public storage, derive a reader's origin or measure metabolic energy. The outcome is one chooser's next opportunity, with no claim about population fitness.
