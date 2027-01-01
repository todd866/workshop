# Do both types persist when neither is rare?

In the deterministic [resource model](RESOURCE_WINDOW.md), yes. Fix demand strictly between the two crossings for the chosen supply rule. From any initial mix containing both types, both frequencies eventually stay above a positive bound independent of that mix. This allows oscillations. It gives neither a unique final proportion nor protection against random extinction.

## Forming mixed patches

Each generation, reassemble patches of five families within each inherited class. For a focal family the other four are independent draws from that class. If a class is empty it contributes no offspring. Track four abundances, one for each type and parental class, and divide all offspring by the same total.

Suppose j of the five families contribute. Among them i split, and h noncontributing families split, with independent binomial counts and split probabilities 2⁻²⁶ and 1/2 respectively. Each of the 2i separated contributors has 2h possible noncontributing partners among 2(i+h)−1 candidates. Count transfers per family by dividing expected cross pairs by two. Write F(j) for the average of 2ih/[2(i+h)−1], taking zero if either count vanishes.

In the notation of the [local contest](LOCAL_CONTEST.md), C is the paying matrix after attachment fees, S the nonpaying matrix and T the gift matrix. Before resource limitation the columns come from

    C − F(j)T/j                 for a contributor present in the patch
    S + F(j)T/(5−j)             for a noncontributor present in the patch.

The total transfer cancels. For each parental class take D as the corresponding column sum of [jC+(5−j)S]/5. Divide the columns by 1+kD before averaging over neighbours. For class-wide supply replace j/5 in D by the contributor frequency in that class. At rarity these rules recover exactly the earlier growth comparisons.

## Why an unfavourable starting class cannot cause permanent loss

Fix one type X and call the other Y. Each type has a positive offspring matrix that varies continuously with the two within-class frequencies. For fixed finite k the finitely many patch columns are strictly positive. This follows from the positive pre-supply entries checked in the replay and positive denominators. Class-wide supply also has bounded positive denominators. Consequently after one generation each class contains at least a fixed fraction of each type's own total. A globally rare type must then be rare in both classes.

At the boundary where X is rare, weight the two classes of X by a positive left eigenvector of its boundary matrix, and do the same separately for Y. For rows (a,b),(c,d) and larger root λ, weights (1,(λ−a)/c) work. Thus each weighted column growth factor equals its type's larger root regardless of the current class mix.

By strict invasion, X has the larger root. Continuity preserves a positive gap between the smallest weighted X factor and the largest weighted Y factor whenever X is sufficiently rare in both classes. Let r be weighted X abundance divided by weighted Y abundance. Positive fixed weights make this ratio comparable to ordinary odds. Below some threshold r grows by at least a fixed factor greater than one. Everywhere else its next value is at least a fixed positive multiple of its current value by positivity and boundedness. Hence it eventually crosses a positive floor and can never fall below that floor again. Apply the same argument with the roles exchanged and new weights. This argument applies separately at each interior demand and need not give a common floor up to the endpoints.

## Quantitative check for patch supply

The [exact replay](../checks/verify_mixed_persistence.py) uses rational approximations to choose weights, then checks the inequalities directly. For both types all weights lie between 0.9 and 1.1, entries are at least 0.00001 and column totals lie between 0.9 and 2 at the three tested demands. Thus each within-class X frequency after one step is at most 400000r, since the unweighted odds are at most 11r/9 and each Y class contains at least 0.00001/2 of Y. Weighted growth factors lie between 1/2 and 3.

Let g be the minimum weighted X column factor minus the maximum weighted Y column factor with zero X neighbours. Let L be the sum of the worst drop in that minimum and worst increase in that maximum over all neighbour counts. If each class has X frequency at most p, the probability of any X neighbour is at most 4p. The gap is at least g−4pL. Choose p = min(1,g/(8L)) for the positive losses in the replay.

Below r = p/400000 the gap is therefore at least g/2 and the next ratio is at least (1+g/6)r. Above that trigger it can fall by at most a factor of six. Thus the eventual ratio floor is p/2400000. Converting odds back to frequencies gives the weaker bound p/4000000 for the X share.

| Demand k | Eventual lower bound for each frequency |
| ---: | ---: |
| 0.000149 | 5 × 10⁻¹⁴ |
| 0.01 | 3 × 10⁻⁹ |
| 0.033560 | 5 × 10⁻¹⁴ |

These are conservative guarantees, not predicted frequencies. They can be far below a single family in a finite population. Total abundance might also shrink.

[Lean](../lean/mathlib/Unification/Signalling/MixedPersistence.lean) checks the four-neighbour probability bound, gap arithmetic, ratio improvement and a finite-time barrier. For the barrier take start as the smaller of the initial positive ratio after one step and the floor, and increment as g times start divided by six. The linear lower bound eventually reaches the floor over the reals. The class estimates, continuity argument and passage to eventual persistence are on paper.

    (cd lean/mathlib && lake build Unification.Signalling.MixedPersistence)
    python3 -B checks/verify_mixed_persistence.py
