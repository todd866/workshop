# Can contact select useful timing without resetting either oscillator?

A pair of signals can carry [agreement through arbitrary delays](RELATIVE_INPUT.md). Recovering the individual answers requires more. Here repeated contact selects pairs with useful relative timing. Access to a second output removes that selection, while remembering which output fired allows better decoding without selecting pairs at all.

## A payment rule

Each pair has two private four-tick offsets. Each sends a pilot with half-turn sign a or b determined by its offset parity. A unit packet splits between the sum and difference ports in proportions (a+b)²/4 and (a−b)²/4. For equal signs the sum port gets everything. For opposite signs the difference port gets everything.

The receiver can initially use only the sum port. A full unit maintains the contact. An unfunded pair separates and a fresh pair with independent uniform offsets takes its place. A retained pair has probability e of an odd relative slip before use, with 0 ≤ e ≤ 1/2. The reader gets no pilot outcome. The subsequent message uses the same relative timing as the pilots up to this slip. All pairs use the same coefficient convention and answer new independent queries. Replacement, packet provision and pilot production are supplied mechanisms.

Write q for the fraction of even offsets **relative to the partner**. Starting at 1/2, the next fraction is

    q′ = q(1−e) + (1−q)/2.

The first term counts retained pairs and the second counts new matches. Uniformity within each parity class is preserved. The best individual accuracy is therefore q′. The fixed point is 1/(1+2e), and each step multiplies its distance by 1/2−e. No surviving pair needs to adjust its phase towards its partner.

## When does it pay?

Use one pooled reserve per unit population. Charge 0.2 to install each of two channels once. Each round prepay two units per channel for upkeep plus one for the pilot packet. Routing that packet maintains a successful contact and earns no additional refund. A failed contact spends the full packet too. Reader hardware remains in place across partner changes. Each query earns six times its accuracy above chance, as in the [reserve example](SHARED_RESERVE.md). The conversion from task score to supply and the packet price are assumptions. These are deterministic population averages.

The operating surplus after contact is 12(q′−1/2)−5. Given enough initial credit to reach the threshold, it becomes strictly positive exactly for **e < 1/22**. A round can also cover the one-time installation charge from its own return eventually if e < 1/38. That second comparison does not repay prior losses. Even without slips, starting from random pairs needs 7.9 units to prepay every round.

At e = 1/22 every round loses resources. Yet an initial 287/30 units suffices forever. After n rounds the remaining reserve is

    5 + (25/6)(5/11)ⁿ.

The limiting five units are exactly the next prepayment. A smaller initial balance subtracts the same shortfall at every step and eventually fails. With e above 1/22 the limiting loss is strictly positive, exhausting every finite reserve.

## Controls

* **Both ports available, outcome forgotten.** Every pair stays. Starting from fair offsets, the population remains fair. Individual accuracy stays at chance.
* **Both ports available, outcome retained.** One bit tells the reader whether to invert both decoded signs. Accuracy is 1−e, so positive operating surplus requires e < 1/12 before any extra fee for the bit. At e = 1/22 an extra fee preserves positive surplus precisely below 5/11 per round.

Selecting partners and remembering how to interpret a partner can thus substitute for one another. The cost of acquiring and clearing that bit has not been derived. The model assumes the mixer, pilot, supply and reassignment rule. It explains a change in the composition of contacts. Frequency locking within a pair remains open.

## Checks

[Lean](../lean/mathlib/Unification/Signalling/PaidContact.lean) checks the port identity, the sign reversal, threshold inequalities, finite crossing bound, critical balance and continuing losses. The convergence and minimality arguments above are analytic. [Python](../checks/verify_paid_contact.py) independently enumerates phase pairs, evaluates whole-record decoding, compares both controls and replays the reserve with exact fractions.

```sh
(cd lean/mathlib && lake build Unification.Signalling.PaidContact)
python3 -B checks/verify_paid_contact.py
```
