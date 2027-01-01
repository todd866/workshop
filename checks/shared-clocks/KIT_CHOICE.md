# Can a shared clock spread within a population and become harder to establish elsewhere?

[Tray process](KIT_BOND.md) · [Pair dynamics](../clock-founders/KIT_KIN.md) · [Finite founding](../clock-founders/KIT_SEED.md) · [Lean](KitChoice.lean) · [Exact checks](kit_choice.py)

Two producers can share a signed count by delivering all their output together. How could one choose when to keep a partner without a type label, synchronized sampling or a shared time unit?

**After a joint delivery, watch what changes your own tray next.** Sometimes the delivery reverses before you reload. This happens more often with a partner who also relies on the joint outlet. One return in the last five readings is enough to make keeping a partner worthwhile under the founding criterion below.

There is a conflict between scales. In a new population, five readings beat every constant retention probability. In an established population using this rule, a mutant that looks further back can increase from rarity. Extending the lookback makes it easier to find at least one old return even with a private partner. This weakens the ability to form fresh shared pairs elsewhere.

## What the producer knows

Use J and P from [KitBond](KIT_BOND.md). Both have a tray and stacks of packets. J delivers through the joint outlet only. P also delivers privately. The per-move net returns in units of $1/3360$ are 224 per end in JJ, 110 to J and 225 to P in JP, and 140 per end in PP. All J output is joint. The underlying tagged packet moves have reciprocal weights and use prepared stocks.

Let a J producer begin a reading when a forward joint delivery empties both trays. Stop at the next change in **its own** tray. It sees a return if the output stack pays back a packet, and a miss if the input stack supplies one. Ignore all moves that only affect the other tray. For a partner of private fraction $d=0$ or $1$, the return probabilities starting with both trays empty and with only the partner full are $p,q$. The [four-state rows](kit_bond.py) give

$$
(1+r+s)p=r+s q,\qquad (2+d)q=(1+d)p,
\qquad r=(2-d)/4,\quad s=1+d/2.
$$

The answers are $p_J=1/4$ and $p_P=1/7$. Each new forward joint delivery resets the trays. The previous reading must already have ended, because J must be full to deliver again. In the interior walk, tag contents do not affect tray rates. Recurrence and the Markov property therefore give independent readings for one producer with a fixed partner. No independence between the two producers is needed.

A policy chooses a probability of keeping offspring paired from the last $n$ completed local readings. For the rule “keep if any return”, a counter of consecutive misses capped at $n$ suffices. In a JJ pair a fair draw selects one of the two J votes. In a JP pair the only J vote is used. A voter needs only its own sequence. The voting protocol, including P abstention, is an assumption. Every joint delivery provides a new decision based on previous readings. We apply the limiting fraction of keep votes to the **net joint output** of a long encounter. This is an allocation convention. We do not identify surviving packets by their vote or let a decision alter the current encounter.

The resulting retention fractions in JJ and JP are

$$
a_n=1-(3/4)^n,\qquad b_n=1-(6/7)^n.
$$

## Forming a population

Take $N$ slots, initially $c\sqrt N+o(\sqrt N)$ mixed pairs, no JJ pairs and the rest PP. One slot at a time is replaced using output. Establishment means ever attaining 10% JJ. Keep the [finite founder assumptions](../clock-founders/KIT_SEED.md), changing only retention. For JJ fraction $x$ and mixed fraction $s$, let

$$
Z=140+84x+27.5s,\quad u=224(1-a)x+55(1-b)s,\quad v=(112.5-55b)s+140(1-x-s).
$$

The next pair has probabilities proportional to

$$
(224ax,110bs,0)+(u^2,2uv,v^2)/(u+v)
$$

with denominator $Z$. The empty pool contributes zero. For any fixed five-reading rule the limiting establishment probability is bounded above by

$$
1-\exp\left(-\frac{121}{336}c^2\,G(a,b)\right),
\qquad G(a,b)=(1-b)^2\max\{0,1-5/(8a)\},
$$

taking $G(0,b)=0$. The bound is attained by the five-reading rule above and each longer “any return” rule.

To check the reduction, the [rare-lineage proof](../clock-founders/KIT_SEED.md) changes in two places. The rate of copying intact JJ pairs is $8a/5$, while the rare immigration rate is $(55/140)^2(1-b)^2 c^2 e^{-3t/7}$ in units of $N$ replacements. The mixed decay rate stays $3/14$ because the individual outputs do not change. Before a JJ forms, use $b$ in the entire isolated-founder bound. These substitutions give the same upper argument, including critical extinction.

For the lower bound at five readings, $Z\le224$ and $u+v\le Z$. The Lean inequality `growth_barrier` gives

$$
224a_5x+u^2/224\ge(Z+1)x\qquad (0\le x\le0.1).
$$

Thus below target the probability of losing one JJ divided by that of gaining one is at most $224/225$. For $n\ge6$ even $224a_n$ alone exceeds $173.15+1$, while $Z\le173.15$ below target. Once $K$ intact pairs exist, the chance of falling to zero before target is at most $(224/225)^K$. Apply the finite-window branching approximation, then let the window and $K$ grow in that order. No approximation to the dynamics at positive density is needed.

### Why five readings suffice for this optimum

Fix the available observations to exactly five, with arbitrary randomization on all 32 ordered histories. For a history containing $i$ returns, its likelihood ratio under JJ versus JP is $(7/8)^5 2^i$. Write $a_*=781/1024$, $b_*=9031/16807$ for the “any return” rule. The number

$$
\frac{2a_*(8a_*-5)}{5(1-b_*)}
$$

lies strictly between the likelihood ratios for zero and one return. Maximizing a linear functional separately on each history therefore gives

$$
5(1-b_*)(a-a_*)\le 2a_*(8a_*-5)(b-b_*).
$$

For $a>5/8$ set $X=(1-b)/(1-b_*)$ and $Y=(1-5/(8a))/(1-5/(8a_*))$. The inequality and the tangent bound for $1-5/(8a)$ imply $2X+Y\le3$. Consequently $X^2Y\le1$, proving optimality even for policies that use order or randomization. At lower $a$ the upper bound vanishes. Lean checks the scalar optimization using the six averages within return counts. Histories with equal counts have equal weight under each hypothesis, so these averages lose nothing.

This optimum is specific to five observations. Among “any return” rules of length at least five, the founding score decreases strictly. The survival term $1-5/[8(1-(3/4)^n)]$ is positive, increasing and concave there, so its consecutive ratios decrease. The other factor has constant ratio $(6/7)^2$, and direct substitution gives $G(a_6,b_6)<G(a_5,b_5)$. Longer histories used with different decision rules can do better.

## What a rare mutant can do after establishment

Use a different experiment. Fix a resident interior equilibrium of the infinite mixing model, and let a new J inherit a different voting rule. Inspect initial growth at arbitrarily low frequency. This calculation does not presume fixation, successive substitutions or a stationary finite population.

Let $x,y,y,z$ be the ordered pair frequencies, so $s=2y$. Write $w=Z$, $q=x/y$, and $p=u/(u+v)$ for the J fraction in the unpaired pool. At stationarity,

$$
224q+110=w(q+1),\qquad p(w-110b)=(1-p)q(w-224a).
$$

The first identity is the J row total. The second divides the JJ and JP entries left after intact pairs are subtracted. The [rank-one argument](../clock-founders/KIT_KIN.md) gives the equilibrium equation

$$
(225-w)(w-110)w(w-224a)=(224-w)(w-140)(w-110b)^2.
$$

For $5/8<a<1$ and $0\le b\le a$ there is a unique root between $224a$ and $224$. The difference is negative at $224a$ and positive at $224$. Substitute $w=(140+224t)/(1+t)$ and clear $(1+t)^3$. The constant and linear coefficients are negative and the cubic coefficient is positive. Indeed the constant and cubic do not depend on $b$. Decreasing $b$ from $a$ only decreases the linear coefficient because the subtracted term after substitution is $84^2t[(140-110b)+(224-110b)t]^2/(1+t)$ before the two terms are combined. Its linear coefficient is $84^2(140-110b)^2$. The equal-rate signs are checked in [KitKin](../clock-founders/KitKin.lean). One sign change proves uniqueness. The positive residual table gives the equilibrium as before. For $a=1$ the interior comparison stops applying.

For mutant vote probabilities $a',b'$ against J and P, respectively, let $l=(a+a')/2$. Descendants of a mutant paired with a resident J travel together with probability $l$, since only one vote is selected. Otherwise it draws a new partner from the pool. Its offspring matrix, columns indexed by current partner J or P and rows by next partner, is

$$
M=\begin{pmatrix}
224[p+(1-p)l] &110p(1-b')\\
224(1-p)(1-l)&110[1-p(1-b')]
\end{pmatrix}.
$$

The linearized drift on mutant pairs with residents is $M/w-I$. A new mutant-mutant pair from mixing has quadratic frequency. Initially supplied mutant-mutant pairs would add a separate diagonal factor $224a'/w$ and can feed this block. A positive growth result for the block needs no mutant-mutant pairs. If $b'=1$, a mutant introduced only beside P cannot access the growing J-partner lineage at linear order. The finite-window mutants considered below all have $b'<1$.

Relative to the resident, the first row applied to $(q,1)$ changes by

$$
D=112(1-p)q(a'-a)-110p(b'-b).
$$

The determinant of $wI-M$ equals $-(224-w)D$. The smaller eigenvalue is at most the lower diagonal entry, hence at most 110, below $w$. Therefore the sign of the rare growth exponent equals the sign of $D$, or equivalently of

$$
112(w-110b)(a'-a)-110(w-224a)(b'-b).
$$

Three conclusions follow.

1. **Constant retention.** At $a=b=k$, changing both rates by the same amount gives a coefficient $2w+12320k>0$. Thus the earlier optimum $k=(5+\sqrt{345})/32$ is invadable by a higher constant rate. The five-reading rule can also invade it, because $b_5<k<a_5$. In reverse, the constant optimum loses in both the resident-partner block and the mutant-mutant block.
2. **Ignoring the absence of a return.** Start at five readings. Keep whenever there was a return and keep with probability $v$ even after five misses. For any resident $0\le v<1$, increasing $v$ is favoured. The Lean lemma `direction` checks this sign. At $v=1$ isolated founders cannot form a JJ pair at all.
3. **Looking further back.** At resident length $n\ge5$ let $S=(3/4)^n$ and $T=(6/7)^n$. A mutant adding $d>0$ readings increases the two rates by $S(1-(3/4)^d)$ and $T(1-(6/7)^d)$. We have $112S\le110T$. Using $w\le224$ gives
   $112(w-110b_n)S-110(w-224a_n)T\ge112S(114-110T)>0$.
   Since the first increment has the larger relative factor, the mutant grows. The founding score nevertheless tends to zero along this family.

The selection margin is small. At the five-reading equilibrium a six-reading mutant has dominant multiplier about 1.000545 before turnover subtraction. In a model multiplying this whole block by an extra cost factor, losing 0.1% of output would reverse the sign. A physical comparison needs an account of memory cost, transport and how often populations have to start again.

## Reproduction and limits

Use `python3 -B kit_choice.py` alongside [kit_bond.py](kit_bond.py). The script sums the unobserved partner transitions, checks the support inequality separately on each of 32 histories, brackets equilibria and checks 76 invasion comparisons and 152 small perturbations of the full three-type offspring table. The sign checks use exact arithmetic at rational bracket midpoints. The printed eigenvalues and establishment percentages are numerical.

Compile [kit_seed_paths.cpp](kit_seed_paths.cpp) with `c++ -std=c++17 -O2 kit_seed_paths.cpp -o /tmp/kit_seed_paths`. Run `/tmp/kit_seed_paths --choice`. With 40,000 pair slots, 2,000 initially mixed pairs and 1,000 paths per rule, the results were

| Retention rule | Ever formed JJ | Reached 10% JJ | Predicted limiting probability at $c=10$ |
|---|---:|---:|---:|
| Best constant in the limit | 920 | 304 | 31.51% |
| Any return in five | 1,000 | 713 | 75.13% |
| Any return in ten | 823 | 408 | 42.72% |
| Any return in twenty | 74 | 26 | 2.78% |

These paths use the calculated long-encounter probabilities. The simulation samples population turnover, not individual tray histories or estimation costs. The finite observations differ from the limits. With no flag the earlier four control rows reproduce unchanged.

Run `lake env lean -DwarningAsError=true /path/to/KitChoice.lean` with Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The 17 statements check the two return equations, optimization bound, determinant, selection signs and growth barrier. The event interpretation, limit argument, equilibrium existence and invasion interpretation are analytical.

This is a conflict between founding and subsequent growth in two specified environments. No generation-wide decision time is required. Neither the voting apparatus nor the global mixing pool has been derived from reversible motion. A population of populations with endogenous turnover and selection on costly memory remains open.
