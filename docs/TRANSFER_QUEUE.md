# Can waiting for a shared resource teach different roles?

Imagine 115 families drawing on one repair service. A family can tell how busy the service is before its turn. That delay tells it something about the others even if nobody sends a message about their intentions.

## What the family has to know

Each family has the same menu of 115 [repair patterns](TRANSFER_PATTERNS.md). A role specifies which 58 of 116 common cues trigger a request. A sweep presents each cue once while the roles stay fixed. Every request takes one unit of service in a fixed priority order. The queue clears between cues.

A family observes the total work ahead of its turn for **every** cue, including when it makes no request. For each candidate role it adds up those observations on the 58 cues where it would request service. Everyone simultaneously chooses a minimum-delay role, keeping their current role on a tie. A family needs neither the identities nor the roles of the other users. A single shortfall flag would supply less information.

## Why the roles separate

Two different roles request service together 29 times. Identical roles overlap 58 times. With i families ahead, c of whom use the candidate role, total delay is

    29(i − c) + 58c = 29i + 29c.

There is always a role unused by the families ahead. Every such role minimises waiting. The first family therefore stays put. Once all earlier families have settled, the next family needs at most one further sweep to settle. From any starting assignment, all 115 roles are distinct and stable after at most 114 sweeps. The population then has the coverage guarantee of the original repair patterns.

## Who bears the cost of a change?

With ties between new options broken by lowest index, an identical start takes all 114 sweeps. Forty seeded starts took 50 to 66. Start instead with roles 114, 0, 1, …, 113 in priority order. Changing the first family to role 0 displaces successive users for 114 sweeps. Changing only the last to role 0 takes one sweep to repair. Recovery means distinct roles, possibly with different owners.

With equal priority in random service order, each other simultaneous request costs half a unit in expectation. Under the same synchronous update and tie rule, an identical start alternates between roles 0 and 1 forever. This example isolates the effect of priority. Other ways of breaking symmetry remain possible.

The [local rule](TRANSFER_LOCAL.md) uses only actual waits and gives a sharp initial reserve.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferQueue.lean) takes the two overlap counts as inputs and proves the delay formula, vacancy, stability and separation. Score errors of at most 14 units preserve strict ordering across a gap of 29. They can break ties between unused roles, so the convergence proof uses exact scores. The [Python check](../checks/verify_transfer_queue.py) computes overlaps from the actual patterns and tests the examples above.

Run `python3 -B checks/verify_transfer_queue.py` from the repository root. With the imported module built, run `lake env lean Unification/Signalling/TransferQueue.lean` from `lean/mathlib`.

**Thesis.** Competition for service can give an organism a reason to attend to its neighbours. The schedule of resource use can itself convey information. This model assumes a shared cue repertoire, priority, memory and a decision rule. It leaves open how those arise and whether the population can afford to learn before coverage is secure.
