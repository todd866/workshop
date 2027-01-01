# Can a defence spread to units that never carried it?

Remove every original defender. In this finite model the remaining population can continue to reproduce the old response. Individual rigidity is only one way to produce the signal that recruits them.

## Withdrawal test

Twelve interior registers start with three copies of each of four phase labels and no copies of the fifth. The fifth label denotes the defence. Of eight exterior registers, k always report that label. The others redraw uniformly on each read. No register has a privileged role in the voting rule.

Each update samples three registers independently with replacement from the twenty. Use the [existing vote](ECHO_REFERENCE.md) and keep its result with probability 4/5, otherwise draw uniformly. Overwrite one uniformly chosen interior register. After 48 updates, remove all eight exterior registers. Continue for 36 updates sampling only the twelve remaining registers. The control changes to copying one reading with the same noise at withdrawal.

| Fixed exterior registers | Defence leads at removal | Leads continuously through 36 more votes | Same test with copying |
|---:|---:|---:|---:|
| 0 | 11.41% | 2.68% | 1.45% |
| 4 | 67.50% | 29.39% | 17.59% |
| 8 | 96.95% | 63.94% | 42.46% |

All percentages are unconditional. Ties end the run. Shorten exposure to 12 updates with all eight fixed and continuous survival falls to 12.02%. The calculation sums exact path probabilities, grouping states by permutations of the four rivals.

**What the receiver can distinguish.** Replace all eight exterior registers by flexible sources that independently emit the defence with probability k/8 and otherwise redraw uniformly on each read. Each anonymous read has exactly the same law as before, conditional on the interior counts. The entire transition kernel therefore agrees at every step. The experiment identifies the effect of exposure. To isolate individual rigidity one would need a receiver that retains source identity or samples persistent partners.

## Recruitment and maintenance

Initially the defence has read probability x/100 with x = 8+4k. Each rival has probability (23−k)/100. The first vote's excess probability of writing the defence over copying, before common redraw noise, is

    5x(100−x)(k−3) / 1000000.

Four fixed sources suffice for that advantage. Three give equality. This is a first-write threshold only.

After removal let p be the fraction carrying the defence and a,b,c,d the rival fractions. The vote returns the defence with probability

    V = p(1−a²−b²−c²−d²)+(1−p)p².

With retention r the expected change in the number carrying it is (1−r)/5+rV−p. Concentrating rival support decreases V. Compared with evenly divided rivals the penalty is p/4 times the sum of squared differences over the six rival pairs.

In a separate population of twenty at r = 4/5, counts (8,5,3,2,2) give expected growth of 2/625 per update. Counts (8,5,5,2,0) give decline of 4/625. The leading response and its strongest rival have identical counts in both cases.

## Limits and biological reading

For r below one a particular sequence of n overwrites can reset every interior register to one rival with probability at least [(1−r)/(5n)]ⁿ in any n-step block. Continuous survival therefore tends to zero. A long-lived response can be lost. Voting also uses three reads per overwrite versus one for copying. The comparison holds update count fixed and gives no energetic advantage by itself. The reversible vote keeps offsets, whereas this population calculation omits their storage and reset.

**Thesis.** A defence becomes internal in a measurable sense when the units it recruited maintain it after its source disappears. To distinguish continued signalling from local maintenance, remove the source and compare the remaining population with and without collective feedback. The model supplies the recognition rule and access to the exterior. It establishes neither psychological identity change nor the evolution of that rule.

[Lean](../lean/mathlib/Unification/Signalling/EchoRenew.lean) verifies the recruitment, drift and rival identities. The [exact calculation](../checks/verify_echo_renew.py) checks the vote against ordered triples and propagates finite populations. The anonymous-source equivalence and eventual-loss bound are arguments on paper. Run `python3 -B checks/verify_echo_renew.py` and, from lean/mathlib, `lake build Unification.Signalling.EchoRenew`.
