# Can a costly movement sensor spread if every first edit loses?

In a deterministic population with sustained single-bit mutation, yes. Start with passive copiers and no contacts. By generation 8,750,003 at least 60% of the population funds the shared gate, monitors one unit and resets only on stillness. The share stays at least that high. The time is a conservative upper bound. There is no claim of rapid assembly in small populations.

## What can change

Keep the [movement game](ECHO_TARIFF.md) with accurate contacts. Five binary choices give 32 types.

* Each of two contacts can be present or absent. Start a latch at zero. Each monitored unit that moves toggles the latch. With both contacts, two movements cancel.
* Two output entries specify copy or reset for latch zero and one. They select the table for the next two decisions.
* The final bit commits the reader to paying for the wider gate before meeting a partner.

Each contact costs 500 million score units per encounter even if unused. Unequal entries cost another 500 million, even if only one entry is reached. The gate price is 900 million. Each unit is 2⁻⁴⁴ of a correct decision. One contact and two different outputs therefore cost the same as the earlier sensor. Toggle coupling, editable entries and these prices are supplied. There is no reward for a particular wiring.

Against the initial population, installing either contact alone loses 500 million. Changing the reachable entry loses 725,605,619 units, changing the unused entry loses 500 million and paying alone loses 121,432,320. A process accepting only improving single edits cannot start.

## Which wiring wins?

The [exact checker](../checks/verify_echo_contacts.py) evaluates all 32 types on the four relocation masks. It indexes the contacts by the two low bits, the reset decisions by bits two and three, and funding by bit four. For payers, types 21 and 22 tie for first. Either contact alone distinguishes neither unit moving from both moving at the wide gate. Two contacts erase that distinction because both units move together.

For abstainers, monitoring both units and resetting on even parity wins initially. At the narrow gate only one can move, so the pair of contacts detects any movement. The best abstaining response changes to a single contact at contributor fraction 753258227/4855730688, about 15.51%. At that point the two alternatives tie. The ranking follows from affine scores at the endpoints and crossing. This changes which contacts are useful as contributors become more common.

## Why a majority persists

Reproduce in proportion to 2⁴⁴ plus expected net savings against a random partner. Each offspring independently flips one uniformly chosen bit with probability 1/100000 and otherwise copies the parent. Use exact frequencies. Write x for the fraction paying and y for the fraction of types 21 and 22 together. Their fitness P is 70383747074673/4.

1. The ratio of minimum to maximum fitness across types and mixtures exceeds one half. Each specified edit therefore carries at least one ten-millionth of its parent fraction into the next generation. The path 0 → 1 → 5 → 21 guarantees y ≥ 10⁻²¹ after three generations. All paths are allowed.
2. In millions of units, other payers earn at least 3600 less than P. Every abstainer earns at most P minus 870 million plus 4435 million times max(0, x−0.6). Check the three breakpoints 0, 0.6 and 1. Since 1−x ≤ 0.4 when the extra term is positive, the deficit of mean fitness from P in millions is at least

       3600(x−y) + 870(1−x) − 1774 max(0, x−0.6).

3. For y ≤ 0.61 this deficit is at least 320 million. Counting only faithful descendants gives y′ ≥ (1−1/100000)Py/(P−320000000) ≥ (125001/125000)y. For y > 0.61 the global fitness ratio, including the chance of no edit, gives y′ ≥ 60y/61 > 0.60.
4. Once reached, 60% is therefore preserved. Below it each block of 125,000 steps at least doubles the initial share by adding at least one 125,000th of that starting share per step. Seventy doublings from the seed exceed one, forcing an earlier crossing.

[Lean](../lean/mathlib/Unification/Signalling/EchoContacts.lean) checks the deficit inequality, growth factor, persistence and finite-time majority from the seed and step bounds. The checker derives the score bounds, the path and the retention ratio. The translation from proportional reproduction to these bounds is given above.

Run `python3 -B checks/verify_echo_contacts.py` at the root and `lake build Unification.Signalling.EchoContacts` in `lean/mathlib`.

The [finite sampling comparison](ECHO_SAMPLING.md) tests the same five edits with 100 offspring.

**Thesis.** A response that could pay for itself once assembled may require several individually costly changes. A supply of rare variants can bridge the gap in a frequency model. A fraction of 10⁻²¹ need not correspond to a single individual in a finite population. This leaves the waiting time and risk of extinction in finite groups open.
