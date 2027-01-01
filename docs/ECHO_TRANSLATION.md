# When can unfamiliar groups repair a shared code?

Two groups trained separately can attach opposite meanings to a bit. If both always reverse their interpretation on the same failure, they leave their relative interpretation unchanged. If each flips independently with probability one half after a reported failure, the groups can improve together.

## What the groups know

Freeze the stochastic sender and receiver policies from [contact learning](ECHO_CONTACT.md). The sender group can invert its outgoing bit and the receiver group can invert the incoming bit. Each group retains a shared orientation for the duration of contact. The model grants this group memory and a common success flag. It gives neither group the other group's policy or the correct orientation. This is a variant of [win-stay, lose-shift](https://www.nature.com/articles/364056a0).

Let u and v denote forecast accuracy under the two relative orientations. Each partnership begins with a fair random orientation and lasts a geometric number of encounters, continuing after each encounter with probability s below one. On each trial the common flag is inverted independently with probability e. Given a reported failure, let f be the probability exactly one group flips.

* Always changing together or never changing gives f = 0.
* Independent decisions with identical flip probability h give f = 2h(1−h), maximal at h = 1/2.
* Assigning one group to change and one to hold gives f = 1.

## Return including early mistakes

A reported failure at accuracy x has probability A(x) = e x + (1−e)(1−x). Let p be the chance of the first orientation at a randomly sampled encounter in the renewal process. For fixed u,v it satisfies

    p = (1−s)/2 + s [p(1−f A(u)) + (1−p)f A(v)].

Equivalently, weight the orientation at trial j, starting at zero, by (1−s)s^j. This counts every trial, including the first. The resulting accuracy is expected total successes divided by expected duration. Its gain over fair orientation is

    s f (1−2e)(u−v)² / [2(1−s + s f (A(u)+A(v)))].

The denominator is positive. For distinct accuracies and positive continuation, feedback better than chance makes the gain strictly increasing in f. Fair feedback has no value and systematically reversed feedback harms this rule. With independent flip probabilities h and j, the relative change probability is h+j−2hj. Each side then prefers to change if the other changes less than half the time, and to hold if the other changes more. This gives two complementary best-response pairs when group interests coincide. It does not establish how those roles are acquired.

## How long must contact last?

For each unit-variance channel, train 12 groups for 60,000 encounters each as before. Evaluate all 132 ordered pairs of distinct groups, with uniform pair weights. These pairs share training runs. The target is the best unaided three-reading forecast accuracy of 5/6. Entries are the first **integer mean duration** 1/(1−s) at which average performance exceeds it. They are not the trial when every partnership succeeds.

| Repair rule | K = 3 | K = 4 |
|---|---:|---:|
| Both always reverse | Never | Never |
| Both independently toss fair coins | 15 | 4 |
| One reverses, one holds | 8 | 3 |
| Independent fair coins, 10% flag errors | Never | 6 |

At K = 3, fair orientation yields 81.1583%. With 10% flag errors and mean duration 1,000 the coin rule gives 82.9824%. The limiting gain over fair orientation is at most 1 + 10/999 times the gain at 1,000 because f(A(u)+A(v)) is at least 0.1 for every pair. Even allowing for rounding the limit stays below 83.01%. The same error rate permits a gain past 5/6 at K = 4. The calculation uses floating-point policy scores and a written limit bound.

**Thesis.** Repeated contact can make an arbitrary convention useful to strangers. Simultaneous correction can cancel out, creating an incentive for different roles. This model supplies a binary translation option and ignores the resource cost of group memory. It compares forecast accuracy, without establishing a metabolic advantage.

[Lean](../lean/mathlib/Unification/Signalling/EchoTranslation.lean) checks the centred update, gain identity conditional on the balance equation, symmetric flip identity and denominator comparison. The renewal argument and best responses are on paper. The [replay](../checks/verify_echo_translation.py) checks balance and gain numerically for the trained groups.

    (cd lean/mathlib && lake build Unification.Signalling.EchoTranslation)
    python3 -B checks/verify_echo_translation.py
