# Can testing and the ability to transfer cycle together?

Take the [display task](COURTSHIP_TRANSFER.md) with a new question after an informative set of demonstrations. Let x be the fraction of candidates able to transfer the rule and y the fraction of choosers who test. In a mixed pair a tester picks the learner with probability 21/32. A random chooser picks it with probability 1/2.

## A model of choice

In a large population the learner's share of matches is

    x² + 2x(1−x)(1/2 + 5y/32) = x + (5/16)yx(1−x).

Dividing each type's match share by its population share gives a difference of 5y/16 in matches per candidate. Suppose matches are worth V to candidates, a learner pays an extra c, and a chooser pays k to test. Assume a successful match with a learner is worth an additional W to the chooser. For example, if the partner will face one more independent novel task worth B for success under the same statistics, W = 5B/16. Without a future payoff or another reason to prefer the skill, W can be zero.

Use continuous proportional selection in the two populations, with a = 5V/16 and b = 5W/16. The resulting equations are

    dx/dt = x(1−x)(ay − c)
    dy/dt = y(1−y)(bx(1−x) − k).

A local convention may be reversed throughout without changing either equation. We assume the convention, the candidate types and the choice strategies. The model tracks their frequencies and leaves the origin of the convention open. It omits linkage, inheritance between roles and demographic noise.

## Two outcomes with the same payoffs

For 0 < c < a and 0 < 4k < b there are two interior equilibria. Both have y = c/a. The learner frequencies x₋ and x₊ are the smaller and larger roots of x(1−x) = k/b. Below both x₋ and c/a the two frequencies decrease to zero. Indeed, both per-capita disadvantages stay bounded away from zero as the frequencies decline.

Near the upper equilibrium the same equations give closed orbits. In the open square define

    H = −c log y − (a−c) log(1−y) − bx + k log(x/(1−x)).

The partial derivatives are −(bx(1−x)−k)/(x(1−x)) and (ay−c)/(y(1−y)). Their products with the respective velocities cancel. H is constant along each trajectory. Its second derivatives on the diagonal are k(2x−1)/(x²(1−x)²) and c/y² + (a−c)/(1−y)², with zero mixed derivative. The lower equilibrium is a saddle. The upper one is a strict nondegenerate minimum. Nearby regular contours are closed curves with nonzero velocity, hence periodic orbits. Conservation prevents neighbouring trajectories from converging onto one preferred cycle.

When almost every candidate can transfer, paid testing rarely changes the match. Testing declines. Once few choosers test, the extra cost of learning matters more than its mating advantage. As the population becomes mixed again, testing regains value. If testing becomes too expensive or the ability too rare, this feedback can fail.

## Check

This is a paper derivation. Lean checks the underlying one-round incentives in the linked note. Run `python3 -B checks/verify_courtship_dynamics.py` for a numerical check with a = b = 1, c = 1/2 and k = 3/16. From (0.8, 0.5), two step sizes give a return interval of approximately 41.38 model time units. From (0.2, 0.4) both frequencies decline. The parameters illustrate the equations and have no calibration to animals.
