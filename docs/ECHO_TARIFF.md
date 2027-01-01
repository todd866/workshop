# Can a receiver pay for itself without knowing who paid?

A reader sees whether one specified resource unit moved. That bit has exactly the same distribution whether the gate was upgraded or left alone. Yet matching a memory rule to the movement increases the reader's own expected score enough to pay for sensing, even in a population where nobody funds the gate.

In the [shared gate game](ECHO_SPONSOR.md) at the same gate price, the equilibrium share of contributors rises from 15.75% with fixed tables to 79.71% with this option. With an independent 8% chance of reading the bit backwards the share is 76.85%. These are equilibrium fractions in an infinite population. Payoff differences are tiny and convergence can be slow.

## The transaction supplies the cue

Each reader commits to paying or abstaining before meeting a partner. Either payment widens the gate. Each payer pays 900 million units. One unit is 2⁻⁴⁴ of a correct decision. Between the initial write and the two decisions the resources move by a [relocation mask](ECHO_RELOCATION.md). A reader can condition its choice between copying and selective resetting on whether the first unit moved. It keeps that table for both decisions. A conditional table costs 1,000 million units per encounter. Fixed tables are free. This is a price comparison in accuracy units.

| Units that moved | Narrow mass out of 16 | Wide mass out of 16 | Saving from reset over copy |
|---|---:|---:|---:|
| Neither | 6 | 11 | 7,086,773,196 |
| First only | 5 | 0 | −4,613,032,908 |
| Second only | 5 | 0 | −4,613,032,908 |
| Both | 0 | 5 | −14,809,889,844 |

The final column comes from the [conditional two-decision laws](ECHO_CONTEXT.md). The first unit moves with probability 5/16 under either gate. When it moves, copying wins in every possible case. When it stays, the gain from neither moving outweighs the loss from the second moving alone, even at the narrow gate. Thus reset on stillness and copy on movement. This comparison covers all four binary maps to the two inherited tables. It leaves richer responses open.

Let q be an independent flip probability. Relative to copying, the conditional reader's expected gains after the sensing fee are

    N = (863868659 − 10630159794 q)/4       narrow
    W = (15488626289 − 38000988594 q)/4     wide.

For 0 ≤ q ≤ 0.08 these beat both fixed tables in each setting. The inverse map also loses since it assigns the favourable action to the less favourable cue in each case. The narrow advantage over copying vanishes at q = 863868659/10630159794, about 8.13%. Above this the uniform dominance argument fails. If movement is replaced by an independent bit with the same frequency, the response is just a mixture of fixed tables with an added fee. Paying for that cue loses.

## Why more readers fund the gate

A conditional abstainer earns N even with no contributors. A conditional payer earns B+W−c, where B = 778567680 is the wide copier's saving over the narrow copier and c is the gate price. Set s = B+W−N. Against contributor fraction x the payer's advantage over the conditional abstainer is

    s(1−x) − c.

The advantage is positive at zero and negative at one. Thus the fraction at equal returns is r = 1−c/s. At zero noise this is 31420063/39420063. In the fixed-table game a paying reset reader instead breaks even against a passive copier at 122633676/778567680. The local cue increases the return to upgrading because both units stay put more often behind the wide gate. No reward for interpreting a payment was added.

This opens an improving path. A passive copier can first acquire the movement response when nobody pays. A reader with that response can then benefit from funding the gate while contributors are rare. This path assumes access to a movement sensor and a switch between tables. It does not explain their physical assembly.

## Which mixtures reach it?

Use discrete proportional reproduction with fitness 2⁴⁴ plus expected net savings. Assume both conditional roles using the winning map are present initially. Any of the six other types may also be present. Within each funding role the winning map has a uniform positive fitness gap for q up to 8%. Fitness is positive and bounded. Each rival's ratio to the winning type in its role therefore decays geometrically.

With just the two winning types, payer fitness is a constant P and abstainer fitness is P+s(x−r). The next share x′ satisfies

    x′−r = (x−r) [P−r(1−x)s] / [P+(1−x)s(x−r)].

The multiplier is positive since P > s, and below one in the interior since the denominator exceeds the numerator by x(1−x)s. Other types perturb the two role means by geometrically vanishing amounts. For completeness, eventually payers have higher mean fitness below r/2 and lower above (1+r)/2. Hence the share moves inward in those tails. Bounded positive fitness ratios keep a step from the middle or opposite tail a positive distance from either endpoint. Together with the positive shares at that finite time this traps the sequence in a compact interior interval. There the multiplier has maximum strictly below one. Iterating the contraction with a vanishing additive error gives convergence to r. Missing roles cannot appear through proportional reproduction alone.

[Lean](../lean/mathlib/Unification/Signalling/EchoTariff.lean) checks the conditional totals, fee and noise inequalities, exact noiseless threshold and proportional update identities. The mixed-population limit argument is on this page. The [exact checker](../checks/verify_echo_tariff.py) recomputes the four movement cases, tests all maps at the noise endpoints and checks the shuffled control.

Run `python3 -B checks/verify_echo_tariff.py` at the root and `lake build Unification.Signalling.EchoTariff` in `lean/mathlib`.

The [contact model](ECHO_CONTACTS.md) separates the cost of wiring from the cost of switching.

**Thesis.** A receiver can have an economic reason to attend to a resource before anyone provides shared infrastructure. Once that response is available, it can change who is willing to provide the infrastructure. The example leaves open whether this sequence occurred in early life.
