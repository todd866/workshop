# When does a stable defence obstruct adaptation?

When the environment is stable, nine members can benefit from consulting three different sources. When the target changes half the time and each member senses it directly only one round in ten, the same rule falls slightly behind copying one source. Giving members more access to the target reverses that ordering.

## New evidence at a fixed rate

Use the [finite five-phase panel](ECHO_RECURRENCE.md). Before each simultaneous update, the target changes with probability h to one of the four other phases uniformly. Each member independently takes the new current target directly with probability s. Otherwise it copies one member, votes with replacement, or votes with three distinct members. The result survives with probability r = 4/5 and otherwise becomes uniform. Score the expected fraction matching the current target after updating. This holds sensory access fixed. Voting can require more contacts.

## A single unexpected change

After a switch from unanimous agreement, let the target remain fixed for a second round. At the first update the new phase has mass p = u+rs, the old one q = u+r(1−s), and each other phase u = (1−r)/5. For the second update, a vote on three distinct entries beats copying by p[p−(p²+q²+3u²)] before multiplying by r(1−s). Repeated indices dilute this difference by the probability of three distinct draws.

For s < 1 the sign is that of −40s²+65s−21. Thus voting initially slows adoption below s = (65−√865)/80, about 44.5%, and speeds it above that boundary. At s = 1 the panel is bypassed. This threshold describes the second response to a single switch.

## Repeated changes

Long-run percentage matching the current target with nine members follows. Columns use the same s within each row.

| Direct sensing | Switch rate | Copy | Vote with replacement | Vote distinct | Uniform fallback |
|---:|---:|---:|---:|---:|---:|
| 10% | 0% | 42.857 | 56.505 | 65.324 | 26.400 |
| 10% | 30% | 31.636 | 32.386 | 32.177 | 26.400 |
| 10% | 50% | 28.767 | 28.903 | 28.748 | 26.400 |
| 25% | 50% | 40.645 | 41.387 | 41.561 | 36.000 |
| 10% | 80% | 26.400 | 26.400 | 26.400 | 26.400 |
| 10% | 90% | 25.872 | 25.874 | 25.914 | 26.400 |

At 10% sensing and 50% switching, choosing distinct voting independently 60% of the time on unsensed updates and copying otherwise scored 28.916%. This was the best of eleven equally spaced mixtures. The edge over 50% voting was less than 0.001 percentage points. With nine members, voting with replacement implements a mixture with distinct weight 56/81.

## Why the ordering can reverse

Let B = (1+4rs)/5 be accuracy when unsensed members draw uniformly. Take a panel from the ongoing process and ask how accurately it would respond if the target stayed put for one more step. Call this expected probe score X. The chance an unsensed proposal matches a uniformly chosen alternative is one quarter of its chance of missing the current target. Consequently actual next accuracy is

    B + (1−5h/4)(X−B).

At h = 4/5 the target is independent of its past. Above that point a stronger response to the old target predicts worse performance. At 90% switching and 10% sensing the probe gives 30.628% for copying and 30.287% for distinct voting. The latter wins the comparison by tracking the previous target less well. Both lose to the uniform fallback. The probe uses each rule's own ongoing distribution.

**Thesis.** Persistent self-consultation can preserve an acquired response and delay its replacement. Its value depends on what the reader can still learn directly. These results concern agreement in a supplied environment. They do not establish selection of a sensing strategy, a growth rate or a metabolic advantage.

## Checks

[Lean](../lean/mathlib/Unification/Signalling/EchoSwitch.lean) checks the vote advantage identity, the single-switch polynomial and square completion, the copying balance and the algebra of the probe comparison. The probability derivations and long-run bounds are on paper. Run `lake build Unification.Signalling.EchoSwitch` from `lean/mathlib`.

[Integer calculation](../checks/verify_echo_switch.py) reuses the count kernel, sorting the four rivals and averaging over target relabellings before each update. For any bounded potential V and transition matrix P, the long-run expected reward lies between the smallest and largest entries of reward + PV − V because the potential changes telescope. Integer division rounds down at scale 10¹⁴, so the upper endpoint includes one extra unit. All reported intervals have width at most 101/10¹⁴ before display rounding. The copying baseline independently satisfies stationary bias 4s/[5−(1−s)(4−5h)]. Run `python3 -B checks/verify_echo_switch.py` from the repository root.
