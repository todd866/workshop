# Can competition leave a channel open after the resource disappears?

Two readers start closed. A temporary opportunity to compete for food can make each open independently. In the four-slot model, once both have opened, trade can sustain contact and a paid signal can develop later. Neither reader needs to learn a message during the opportunity.

## One contested parcel

Use the [contact game](READER_CONTACT.md) with no free slots. During the pulse an extra unit parcel appears with probability p per encounter at one uniformly random slot. Only an open reader can capture it. If both are open, a fair draw awards it to one of them. The parcel is useful independently of the partner decision. The pulse changes only the available supply. It pays nothing directly for signalling, agreement or contact.

The relative phase is uniform. For open fractions u and v the first reader's expected extra capture is p u (1−v/2). Total expected capture is p [1−(1−u)(1−v)]. A wider opening by the other reader reduces the first reader's return from this resource.

Against a closed neighbour, opening a window of length a at cost c each pays a(p/4−c) before communication charges. A silent reader can therefore start by itself exactly when p > 4c. With c = 0.01 a 4% pulse leaves silence unchanged under strict improvement. Both 5% and 10% pulses open a route out.

## What lasts when p returns to zero?

For each of the 1,600 states, consider every strictly profitable change by one party to its own width and table. Continue whenever any such change exists. At the lower price the exact set from which **every** such path ends in active reporting consists of the 1,024 states where both widths are positive. It includes all 64 table pairs at each of 16 positive width pairs. The four eventual arrangements share one reporting rule.

Starting closed, an improving change by each side can enter that set in two revisions. The worst case depends on what changes during the pulse.

| Revisions allowed during a 5% or 10% pulse | First revision count guaranteeing persistence after removal |
| --- | ---: |
| Opening widths only | 5 |
| Width and response table together or separately | 17 |

These are counts of accepted unilateral changes, with no idle steps. They give no elapsed physical time. Restricting the available moves removes paths in which one side repeatedly revises its table while the other stays closed. With widths alone, one side can lengthen its opening four times before the other has to move. Both tables are free to change after removal.

**Two controls.** At a 10% pulse, a first opening still pays if the slot price doubles to 0.02 or if parcel types never permit reciprocal trade at the original price. In each separate control, every state leads back to closure after removal. Competition initiates the opening here. A different benefit maintains it.

The model supplies the transient resource, compatibility, rules for swapping and strict payoff comparisons. It does not derive fluctuations from underlying physics or estimate how often an actual population follows a path.

## Verification

[Lean](../lean/mathlib/Unification/Signalling/ReaderPulse.lean) verifies the fair split and conservation identities, the marginal return and the entry inequality. The [exact replay](../checks/verify_reader_pulse.py) counts all parcel times and relative phases. For the post-pulse game it starts from the desired terminal states and repeatedly includes a state only if it has successors and all have already been included. This excludes paths that can cycle indefinitely. For each tested pulse the replay checks that the resulting set cannot be left during the pulse, then advances the remaining states one revision at a time until none remain or an outside terminal state is reached.

    (cd lean/mathlib && lake build Unification.Signalling.ReaderPulse)
    python3 -B checks/verify_reader_pulse.py
