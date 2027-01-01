# Can two populations acquire the same reader without seeing the environmental label?

Yes, in a partner choice game. Both populations start with a blank response table. Fresh variants respond to one uniformly chosen four-slot pattern. When readers remember whether their pattern occurred at least once over a long encounter, the rule that detects failure of every slot reaches a limiting lower frequency of 95% in each population. With one transfer per encounter the same process stays at chance.

## The task and the assumptions

A focal reader must identify which of two candidates from the other population shared its environment. One candidate shares the focal law and the other draws a law independently, so the latter may coincidentally share it too. Use the two equally likely [four-slot laws](ROUTE_DIVERSITY.md). All streams are independent conditional on the laws. Each reader sees only its own transfers and reports one bit indicating whether any word in its response table occurred. Choose the candidate with a matching bit, breaking ties fairly. Candidate types are independent draws from the same population. Both populations take turns as focal readers, with simultaneous frequency updates from expected scores.

Copy readers in proportion to their probability of choosing correctly. After copying, replace one in ten thousand by fresh readers, each made by switching on a uniformly chosen entry of a blank table. This supplies every singleton, including the eventual winner. It is recurrent exploration from a blank template, not mutation of the parent's table. The model assumes matching, memory, copying and exploration. It gives no reader the environmental label or a reward for naming a particular pattern. If the task instead pays only for pair agreement, constant readers already achieve the maximum.

## Why a signal grows

Let x and y be a table's probabilities of reporting one under the original and adjusted laws. Write D = y−x. A table hit with probability p on a single transfer has report probability 1−(1−p)ⁿ over n transfers. Let t be the other population's mean D.

The probability of choosing correctly is one half plus half the difference between the shared and independent match probabilities. Expanding those probabilities gives **1/2 + Dt/4**. Therefore a population with mean m and second moment w has mean z after proportional copying satisfying

    (2 + tm)(z − m) = t(w − m²).

A positive partner mean makes the focal mean nondecreasing before replacement. With one transfer, the eight positive and eight negative singleton contrasts exactly cancel. Starting blank, both means remain zero and all tables earn one half. This failure depends on exact symmetry in a deterministic population.

## What changes with memory?

Use n = 3,699,136 from the [fixed reader comparison](ONE_BIT_TRANSFER.md). This duration was chosen to test that result. It does not emerge from the game. The [integer replay](../checks/verify_shared_reader.py) checks all 65,536 tables, including complements because remembering any hit breaks complement symmetry. It encloses powers by repeated squaring rounded outwards at scale 10²⁴.

* Only the singleton containing four failures has D above 0.5. Every other table has |D| below 0.02.
* The mean D of uniform singleton variants exceeds 0.026. Common words almost always trigger the memory under both laws. The rare four-failure word still distinguishes them.
* Initial conditions matter. A mix of 1% winner and 99% of a negative singleton has negative mean. If both populations start there, copying initially favours the negative rule.

From blank, after j rounds both means are at least 0.026[1−(1−0.0001)ʲ] by induction on the copying identity and replacement. Eventually both exceed 0.013 and stay above it. The winner is present from the first replacement. Its advantage in twice the correct-choice probability over any rival exceeds 0.013 × 0.48 > 0.006. Twice its score is at most three. Consequently copying multiplies total rival-to-winner odds u by at most 499/500.

Even counting every replacement as loss of a winner, the new odds u′ satisfy

    9999 u′ ≤ 9980 u + 1.

Iterating gives an upper limit of 1/19 on rival odds, hence a lower limit of 19/20 on winner frequency. This concerns expected reproduction in infinite populations. It gives no guarantee of a rapid transition or of survival in finite populations. Costs of evaluating and maintaining the rule remain outside the payoff.

[Lean](../lean/mathlib/Unification/Signalling/SharedReader.lean) checks the match identities, mean update, sign, odds contraction, replacement arithmetic and invariant bound. The expectation, induction and limiting arguments are on paper. The numerical contrasts use exact integer bounds.

    (cd lean/mathlib && lake build Unification.Signalling.SharedReader)
    python3 -B checks/verify_shared_reader.py
