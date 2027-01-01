# Can competition select which timing relationship survives?

[Lean checks](KitTwine.lean) · [Exact arithmetic](kit_twine.py) · [Half-turn model](KIT_LOOM.md) · [Contact experiment](KIT_MOSAIC.md)

Let five cells pass a signal along a line. At each birth, each internal cell turns both its adjacent contact clocks through a fresh random angle. It can turn them in the same direction or in opposite directions. The three local choices of direction are inherited and can mutate. All eight combinations start equally common. The four initial waiting phases are independent uniform draws.

**Competition for successful transmission favours the two outer waiting phases adding to the same amount as the two inner ones, modulo one turn.** No cell computes either sum. Even late in selection, any three complete waiting phases remain independent and uniform. This strengthens the earlier result about three half-cycle bits.

For every depth of descent from 3.2 million onwards in the expected population of adjustable lines,

* More than 98.4% use the same wiring, starting from 12.5%.
* More than 97.2% both use that wiring and balance the two sums to within 0.05 turns, starting from 1.25%.
* Redrawing any one fixed contact phase independently at the trial lowers mean transmission probability by more than 0.00064. This intervention preserves every three-contact distribution.

This is a small advantage compounded over many births. The depth is a sufficient bound, not an estimate of waiting time. **The gain is too small to cover the fee in the previous contest.** A cheaper adjustment reverses that verdict.

## What reproduces?

Use the five-cell experiment in [KitMosaic](KIT_MOSAIC.md). Four private rotors fire on crossings. The cells start each trial with fresh independent fair binary settings. At disagreement choose the copying endpoint fairly. An adjustable endpoint copies its neighbour. The first disagreement on a contact consumes its available visit, the second cuts the route. This is the two-unit stock example with operating threshold one. A complete live agreement carries a payload. The established path can return a single travelling pulse with period twice the sum of the transit delays. Its existence requires a pulse and a path. The private rotors need never agree in phase or frequency.

Write $x_i$ for the waiting fraction of a turn at contact $i$, numbered from left to right. From the local start of a trial the firings are $(m+x_i)P_i$ for integers $m\ge 0$. Fix arbitrary periods $1\le P_i\le1+10^{-8}$ in common units. They can be rationally independent. There are no synchronous rounds of contact firing. The start of a trial, geometry, source of fresh randomness and storage are supplied.

First consider lines whose five cells are adjustable. Each has expected reproductive weight $1/2-c+p$, where $p$ is the probability of sending a payload and $0.341\le c\le0.346$ is the fee per adjustable cell in the same payoff units. More explicitly, weight each realised schedule by its own expected output before forming offspring. Compare relative weights at equal ancestry depths, independently of how long reproduction takes. This is an infinite-population calculation. There is no reward for a frequency, an angle or a wiring.

## Three local operations leave one free relationship

Encode the three direction choices by a sign string $\sigma$ of length four with $\sigma_1=+1$. A cell between contacts $i,i+1$ adds a uniform angle $u$ to the first phase and $-\sigma_i\sigma_{i+1}u$ to the second. Only the relative sign bit is needed locally. Fresh angles are independent. No device has to assign the absolute signs.

The three rotations conserve

$$h=\sum_{i=1}^4 \sigma_i x_i\pmod 1.$$

In signed coordinates they add $(a,b-a,d-b,-d)$ for three independent uniform angles. Given any target first three signed phases, solve successively for $a,b,d$. Each is determined uniquely by addition on the circle. Thus the new first three are independent uniform even given the parent and wiring. The fourth fills out the sum. Replacing any of the first three by the fourth amounts to a translation and reflection of that coordinate given the other two. This proves the same statement for every triple, even conditional on $(\sigma,h)$. These are distributions at birth before weighting by that trial's outcome.

At each birth, before those rotations, each internal cell independently refreshes with probability $e\le10^{-7}$. A refresh draws a new fair local direction bit and replaces the phase at its left contact by a fresh uniform angle. If any refresh occurs, the new signed sum is uniform given the resulting wiring, even if the new bit happens to match the old one. The rotations are invertible with the random choices retained. Redraws can swap with fresh reservoir entries. Supplying the reservoir and the asymmetric reproduction rule is a premise.

The previous model imposed paired half-turns. Here the continuous rotations still protect *some* combination by construction. Selection determines which combination dominates and its value. The model does not derive the existence of a protected combination from unconstrained interactions.

## The eight competitors

With equal periods, let $S=12288p$ conditional on wiring and signed sum. Scale by 24 orders times 512 equally likely trials per order. For each order, try all 32 initial rows and 16 independent choices of the value copied at the first disagreement on each contact. A second disagreement on the same contact is fatal regardless of its outcome.

| Positive contacts | Number of wirings | $S(h)$ |
|---|---:|---:|
| All, or one sign occurs just once | 5 | $6184$ |
| 1 and 2 | 1 | $6184$ |
| 1 and 3 | 1 | $6176+48h(1-h)$ |
| 1 and 4 | 1 | $6192-48h(1-h)$ |

Every row has the same mean for uniform $h$. The third row peaks at 6188. The last peaks at 6192 when $x_1+x_4=x_2+x_3$ modulo one. Its local directions are same, opposite, same. A common rotation of all four waits cancels. Redrawing any one phase restores all four independent uniform phases.

For the all-positive case use exchangeability. For a singleton sign, let $j$ count the other phases below the singleton. Given $h$, the other three positions are interchangeable. The first two factorial moments follow from the triple law, $\mathbb E j=3/2$ and $\mathbb E\binom j2=1$. Summing the six order counts at rank $j$ gives $1526+16j-4\binom j2$ for a terminal singleton and $1566-16j+4\binom j2$ for an internal singleton. Multiply the expectation by four.

For two positive contacts first draw four unrestricted independent uniforms and condition on their signed sum afterwards. The sum is uniform, so the density of $h$ for each given order divided by 24 gives that order's conditional probability. For sorted values $a<b<c<d$, the five gaps including the boundary gaps have density 24 on the unit simplex. Put $u=b-a$, $v=c-b$, $w=d-c$. The order totals and densities are

| Signs in increasing order | Density | Positive 1,2 | Positive 1,3 | Positive 1,4 |
|---|---|---:|---:|---:|
| ++−− | $D(h)$ | 1028 | 1040 | 1000 |
| +−+− | $A(h)$ | 1032 | 1028 | 1020 |
| +−−+ | $I(h)$ | 1032 | 1024 | 1032 |
| −++− | $I(h)$ | 1032 | 1024 | 1040 |
| −+−+ | $A(1-h)$ | 1032 | 1028 | 1044 |
| −−++ | $D(1-h)$ | 1028 | 1040 | 1048 |

* For $-(u+w)$ the sum $u+w$ has density $12s(1-s)^2$, giving $A(h)=12h^2(1-h)$.
* For $w-u$, the joint density of $(u,w)$ is $12(1-u-w)^2$. Integrating along the difference gives $2(1-|s|)^3$ before wrapping, hence $I(h)=2((1-h)^3+h^3)$.
* For $-(u+2v+w)$ the positive quantity $t=u+2v+w$ has density $\int_{\max(0,t-1)}^{t/2}24(1+v-t)(t-2v)\,dv$. The two pieces are $6t^2-5t^3$ and $(2-t)^3$. Wrapping the negative gives $D(h)=6(1-h)^2-5(1-h)^3+h^3$.

The six densities sum to six. In particular $D(h)$ and $D(1-h)$ generally differ. Combining them as though equal would predict the wrong preferred phase. Multiplying each column by the densities and adding yields the four laws above.

## From the table to a population

For near-equal periods a trial is decided in at most five scans of the equal-period order. A scan without a mismatch has agreement, and four affordable disagreements leave no further affordable one. Each firing among those five scans shifts by at most $5\cdot10^{-8}$ in the chosen units. A changed order requires some pair within this circular distance, including across the boundary of a scan. Conditional on wiring and $h$, each pair is independent uniform. The union bound gives at most $\delta=6\cdot10^{-7}$ error in $p$ uniformly, without further phase noise.

On the space of three local bits and $h$, with uniform reference law, define $E_i$ to average bit $i$ and $h$ together. The three averaging operators are commuting orthogonal projections. The refresh operator $K=\prod_i((1-e)I+eE_i)$ has a symmetric square root $L$ obtained by replacing $1-e$ by $\sqrt{1-e}$ and $e$ by $1-\sqrt{1-e}$. Local rotations restore the conditional triple law after selection, so the reduced density update is exactly $KF$ with $F$ multiplication by the conditional mean reproductive weight for the actual periods.

As in [KitLoom](KIT_LOOM.md), the total weight $T_n$ starting at mass one is $\langle1,(LFL)^n1\rangle$. Positivity gives nondecreasing growth ratios $G_n=T_{n+1}/T_n$, hence $T_n\le G_n^n$. In the last wiring, phases within $10^{-4}$ turns of zero signed sum start with mass $1/40000$. There $S\ge6191.995$. Retain only their descendants with no refresh. They keep the signed sum despite the three fresh rotations at every birth. Therefore

$$T_n\ge r^n/40000,\qquad r=(1-3\cdot10^{-7})(1/2-c+6191.995/12288-\delta).$$

For $n\ge3200000$, $G_n>(1-5\cdot10^{-6})r$ since $(1-5\cdot10^{-6})^{200000}\le1/2$ and $2^{-16}<1/40000$. No giant powers are evaluated. Let $W$ be the last wiring's fraction and $J$ its fraction within 0.05 turns of balance, both measured against the whole population. Outside the band on that wiring $S\le6189.72$. For the population mean $\bar p$,

$$G_n=1/2-c+\bar p,\quad
12288(\bar p-\delta)\le\min(6188+4W,\ 6189.72+2.28J).$$

This gives the stated lower bounds. The drift speed of the winning signed sum on freely continuing rotors is at most $2\cdot10^{-8}$ turns per unit time by pairing the two positive and two negative frequencies. A line starting within 0.05 stays within 0.07 for a million time units if left running. This bound concerns rotor phases, not the survival of the route.

## Can adjustment pay for itself?

Pair one adjustable line sampled at the chosen depth with a mixed line with only its first cell adjustable. The four rigid settings must agree, with probability $1/8$. Then the remaining setting matches or can be repaired on a favourable first copy, giving mixed success $3/32$. The adjustable member earns $c$ less than each rigid neighbour. With equal baseline and a unit benefit to each member for success, the adjustable fraction among pooled offspring increases exactly when $5(\bar p-3/32)>6c$.

* Throughout $0.3413\le c\le0.3417$ adjustment loses this contest at founding and wins at every depth from 3.2 million. Full phase replacement every birth prevents the reversal.
* At the earlier fee $1415/4096$, even the best wiring loses.

A separate control fixes all periods equal. Independent uniform phases redrawn every birth give score 6184. Exactly synchronised rotors need a rule for simultaneous contacts. Draw a uniform permutation once per trial to resolve ties, repeating it on every pass. This gives exactly the same 6184 by the order table. With an arbitrator that always chooses the best fixed order instead, the score is $24\cdot262=6288$, above every wiring here. The advantage over full synchrony therefore depends on which extra ordering resource it gets. Neither tie rule is a claim about a simultaneous physical collision.

These are two-stage comparisons. Mixed competitors do not enter the evolving adjustable population between comparisons. We have not shown spread from a rare mutation in a finite ecological population, selected the narrow frequency range, or derived a clock from an unordered substrate.

## Reproduction and scope

Run `python3 -B kit_twine.py` with Python 3.11+ in this directory. The check enumerates the original tapes, tests all rotations on a seven-point phase grid and recomputes order densities by divided differences on the five simplex knots. All knots are integers, so each wrapped density is cubic or lower on the open unit interval. The script uses six interior arguments and exact fractions.

With Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, let `D` be this absolute directory. From the Mathlib project run

```sh
lake env lean -j1 -DwarningAsError=true -R "$D" -o "$D/KitMosaic.olean" "$D/KitMosaic.lean"
LEAN_PATH="$D" lake env lean -j1 -DwarningAsError=true -R "$D" -o "$D/KitLoom.olean" "$D/KitLoom.lean"
LEAN_PATH="$D" lake env lean -j1 -DwarningAsError=true "$D/KitTwine.lean"
```

Lean checks the additive identities and inverse, finite order totals, singleton arithmetic, a density primitive and endpoints, polynomial identities, inequalities and the conditional operator-to-selection implication. The probability laws, passage to the operator representation, timing and reproduction model are written arguments. Neither the computer check nor the proof is an experiment on living organisms.
