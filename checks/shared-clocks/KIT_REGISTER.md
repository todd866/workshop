# Can competition build a shared count from incompatible contacts?

[Lean lemmas](KitRegister.lean) · [Exact checks](kit_register.py) · [Flexible counts with compatible contacts](KIT_FLEX.md)

Start with two local rotors whose contact patterns disagree at every position. Neither is privileged as the correct pattern. Let one side or the other occasionally change a single marking. Compare the resulting devices by the packets they deliver, with some of the output shared among founders.

**With two founders per group, every repair of one mismatch is advantageous until the first shared count forms. With three founders the first repair loses.** This is a result about a specified family of devices in the long-budget limit. It requires no payoff for agreement, prescribed mutation order or initial working contact. It still requires a shared physical interface and a rule for passing on the two patterns together.

A second result concerns what selects that count. Two patterns can agree in their pair statistics at **every separation** and on the frequency of every short word, yet only one sustains a shared count. The proportion of mismatches in both can approach zero. We can even reverse which pattern wins by changing how many founders share the proceeds.

## What the rotors do

Use the two packet stores of [the previous model](KIT_FLEX.md). Site 1 has five possible output labels per packet and one input label. Site 2 has one output label and two input labels. All have equal energy. A site can convert one packet either way. Each such operation turns its port wheel by one position, with the opposite turn on reversal. Additional phases can rotate by independent amounts on these same moves.

Each wheel carries an inherited circular binary word of length $L$. At a slot $i$ where the two markings agree, a completed pair of outputs can take eight joint labels. If the markings disagree, it can take only one. Write $r_i=8$ or $1$ accordingly, extended periodically to all integers. The contact at the slot can be read from its two marks. One mark can stay on the output when the leading wheel moves on. The wheels can start at different offsets, absorbed into their words. The model supplies aligned slot depths and equal wheel lengths. A mismatch closes the extra channels and still permits single-packet motion.

Let $x,y$ be net changes in the two output stocks starting from equal heights. The next new slot of the first stack is indexed by $x$, and similarly for the second. Use uniform microscopic edge weights. The four possible moves have the following multiplicities.

| State | $x+1$ | $x-1$ | $y+1$ | $y-1$ |
|---|---:|---:|---:|---:|
| $x>y$ | 5 | 1 | $r_y$ | 2 |
| $x=y$ | 5 | 1 | 1 | 2 |
| $x<y$ | $5r_x$ | 1 | 1 | 2 |

The lagging side completes a pair. The leading side opens an unpaired slot. Removing a packet gives one choice per possible input label. Every edge on labelled states has an inverse. We sample a neighbouring state uniformly, so at the level of heights we divide the row by its sum $Z$. This specifies a probability law on the undirected graph. Projected steps need not be invertible. Counting actual transfers compares equal use of the substrate. No port reads the number of past transfers.

For each finite budget $N$ start with more than $N$ packets on either side of both stores. The boundary cannot affect those $N$ moves. Take $N\to\infty$ at fixed word before varying $L$. This interior limit gives a precise meaning to continued motion. A closed finite device at equilibrium has no net current. We use a prepared stock gradient and count packets at particular output locations. The result does not create energy or imply a steady supply of usable work in equilibrium.

## A threshold computable from the word

There is a unique positive periodic sequence $b_i$ of mean one and a number $v$ such that

$$r_i b_i-2b_{i-1}=v.$$

For a direct formula, put $P=\prod_i r_i$ and

$$
 H_i=\sum_{j=1}^L \frac{2^{j-1}P}{r_i r_{i-1}\cdots r_{i-j+1}},
 \qquad b_i=\frac{L H_i}{\sum H_i},\qquad
 v=\frac{L(P-2^L)}{\sum H_i}.
$$

All $H_i$ are positive integers. Substitution telescopes. Iterating the recurrence around the circle proves uniqueness when $P\ne 2^L$. At equality it forces $v=0$ and mean normalisation fixes the homogeneous solution. Averaging gives $-1\le v\le6$. The number $v$ describes the second site's ability to catch up when it is behind, in the unnormalised row units. It is not the number of transfers per second.

Let $U(0)=0$ and $U(i+1)-U(i)=b_i$. The correction $U(i)-i$ is bounded and periodic. The corrected difference $H=x-U(y)$ has conditional expected change

$$
Z\,\mathbb E[\Delta H\mid x,y]
=4-v+\mathbf1_{x\le y}(r_y-1)b_y+5\mathbf1_{x<y}(r_x-1).
$$

For $N$ moves write $X,Y$ for the limiting net output per move at sites 1 and 2. These almost sure limits also give limits of expectations by bounded convergence. We call the count shared when its signed gap has a tight distribution uniformly in the number of moves, and meetings recur with positive frequency.

| Contact test | Gap | $X$ | $Y$ |
|---|---|---:|---:|
| $v<4$ | Grows linearly | $4/(10+v)$ | $v/(10+v)$ |
| $v=4$ | Returns, with zero meeting frequency | $2/7$ | $2/7$ |
| $v>4$ | Uniform exponential tail at fixed readings, recurrent meetings | $s$ | $s$ |

In the last row $2/7<s\le19/64$. The upper endpoint holds exactly for full compatibility. Exponential tail constants can depend very strongly on the word. There is no deterministic maximum lead. Every finite run of advances of either site has a uniformly positive chance at fixed length.

### Why the threshold holds

Consider the countable chain $(x-y,y\bmod L)$. The four positive moves make it irreducible. Write $T_N=\sum_{j<N}1/Z_j$. Bounded increments minus their conditional means sum to $o(N)$ almost surely. Indeed the variance of the sum is at most a constant times $N$ by orthogonality. Apply Chebyshev and summability at square indices and use the bounded jumps between squares. The same statement holds for the maximum through $N$ divided by $N$. The total retraction weight is three in every row, so

$$ x_N+y_N=N-6T_N+o(N). $$

* **Escape.** When $v<4$, $H$ has uniformly positive drift. The ordinary gap eventually stays positive. Thereafter $x_N=4T_N+o(N)$ and $U(y_N)=vT_N+o(N)$. Since $U(y)-y$ stays bounded, substitution gives the first row.
* **Shared count.** When $v>4$, $H$ has uniformly negative drift throughout the positive half. In the negative half the ordinary gap $x-y$ has uniformly positive drift. To see tightness choose a small $\lambda>0$ and use $e^{\lambda H}+e^{-\lambda(x-y)}$. On positive gaps the first term contracts in conditional expectation by a fixed factor below one, by Taylor's formula with bounded jumps, and the other term's next value is bounded. On negative gaps interchange them. Both are bounded near zero. Thus the expected sum is uniformly bounded by iterating a contraction plus a constant. This gives the tails and $|x_N-y_N|=o(N)$ almost surely. Expected time to hit a tie from positive gaps is finite by summing the negative drift of $H$ until the hit, using its lower bound before and at the hit. Use the ordinary gap on the other side. Returns to the finite set of ties therefore have bounded mean starting at ties. Every tie residue is accessible from every other by a bounded number of consecutive pairs of advances with uniformly positive probability. Return to any particular tie has finite mean. The [occupation theorem for irreducible chains](https://www.statslab.cam.ac.uk/~jrn10/Markov/s110.pdf) gives positive frequencies at each state and convergence of $T_N/N$ to a number $t$. The site 1 drift is at least $4/Z$ and strictly greater somewhere, so $s>4t$ and $2s+6t=1$. Thus $s>2/7$.
* **Upper bound.** The corrected count $80x+48y$ on $x\ge y$ and $45x+83y$ otherwise has expected increment 38 under full compatibility, as checked in [KitFlex](KitFlex.lean). At a mismatch away from a tie, the missing channels have increments 48 or 45. Both exceed 38. Removing them strictly reduces the mean there. Every such residue is visited with positive frequency in the shared regime, giving $128s\le38$, strictly if there is a mismatch.
* **Boundary.** At $v=4$ the corrected gap is a martingale until a positive excursion ends. Adding a constant makes it nonnegative when stopped at the tie, so it converges almost surely. An endless positive excursion would have jumps bounded away from zero since the $b_i$ have a positive minimum. Negative excursions end by inward drift. There are infinitely many meetings. On any positive excursion the corrected gap differs from its entry value by a difference of martingale sums, so the largest positive gap through $N$ is $o(N)$. The same bound on negative gaps follows using the ordinary gap and its inward drift. The nonnegative extra terms in the drift identity must then have vanishing time average after division by $Z$. This includes the excess site 1 drift over $4/Z$. Hence both rates equal $2/7$. Some tie residue has $r_y>1$ and thus zero visit frequency. Every other tie can reach it by a fixed positive-probability path of bounded length. Positive upper frequency at any tie would imply positive upper frequency there too, by splitting starts into disjoint blocks of that length and using the bounded martingale argument on the path indicators. Thus all ties have zero frequency. The same reasoning for any fixed state excludes a uniform tightness bound.

The boundary row is conditional and supplies no example of an exactly critical binary word. These arguments concern uniform microscopic weights. The perturbation allowance in KitFlex cannot simply be carried over at a critical threshold.

## Can selection reach a clock without rewarding it?

Suppose $r'$ is obtained by opening one or more extra contacts. Let $b,v$ solve the old problem. Solve the **reversed** new word to obtain $c_i>0$ of mean one with $r'_i c_i-2c_{i+1}=v'$. Reversal gives the same scalar as the forward new word since summing products on all cyclic windows is invariant under reversal. Multiply the two equations by $c_i$ and $b_i$ respectively and sum. The cross terms cancel by a cyclic shift,

$$
 L(v'-v)=\sum_i(r'_i-r_i)b_i c_i>0.
$$

Thus a single repair improves the catch-up parameter, by an amount sensitive to the positions of all other marks.

Each founder carries a pair of rotors. Across a large population, form groups by independently drawing $f$ founders. Each keeps its first output, and the second outputs are shared equally within the group. Founders reproduce in proportion to receipts with faithful transmission between mutations. At finite budget use actual positive stocks including the common initial offsets. As in [the two-site contest](KIT_FLEX.md#which-group-grows), the difference of expected scores $X+Y/f$ decides the direction of selection. The within-group effect comes from the first stock alone. The group term comes from different group compositions. No founder reads the value of $v$.

On the escaping and boundary branch the score is $S_f(v)=(4+v/f)/(10+v)$. For $u<v\le4$,

$$
 S_f(v)-S_f(u)=\frac{(10-4f)(v-u)}{f(10+v)(10+u)} .
$$

* With **two founders**, every single repair increases competitive share before the first shared count. The first site's own receipt strictly falls for steps remaining on the escaping branch. The transition to a shared count also strictly improves the score since the old score is at most $3/7$ and the new one exceeds it. Every path repairing one remaining mismatch at a time must cross, since the completely compatible word has $v=6$. The population cannot improve its score by returning from a shared count to an escaping or boundary word. We do not need a monotonicity claim among partially compatible locked words. Full compatibility has the largest possible score.
* With **three founders**, every repair staying on the escaping branch lowers competitive share. Even a jump straight to a shared count from total incompatibility loses. The all-mismatch score is $11/27$ and the best shared score is $19/48$. Total incompatibility is the global winner at this group size.

These comparisons hold for sufficiently long **finite** budgets for any fixed pair with a strict limiting margin. At fixed period there are only finitely many such comparisons, so a common sufficient budget exists. The argument gives no practical upper bound for it. A sharply different verdict at short budgets is possible. The [earlier calculation](KIT_FLEX.md#how-long-is-long-enough) exhibits one.

A concrete discovery rule is rare substitution. Start at all mismatches. Propose a uniformly chosen mark on either wheel and flip it. Allow a strictly improving variant to replace the resident before another proposal. In the two-founder case, while the count is unshared and $j$ mismatches remain, every mismatched position succeeds and every matched position fails. The expected number of proposals to first sharing is at most $L\sum_{j=1}^L 1/j$. At three founders the population stays at the initial arrangement. At period 38 the checker reaches sharing after 36 repairs if the last two mismatches are opposite, or 37 if they are adjacent.

This mechanism requires access to variation, enough resources to test a variant, selection on expected output and transmission of both wheels as one type. It does not model drift at finite population size. Decisions to fix variants and renew stocks are outside the reversible packet motion. No particular binary convention is preferred. Simultaneously flipping both marks at any position leaves the entire height law unchanged. Different populations can find incompatible conventions. The result establishes access to a shared count **within a pair**. It does not establish that all the pairs in a population align their counts with each other.

## Same pair statistics, different clock

Mark the incompatible slots, counting from zero. Take the following two sets inside a period of 256.

$$
 A=\{0,1,2,6,8,11\},\qquad B=\{0,1,6,7,9,11\}.
$$

The multisets of all 36 ordered differences agree even before reduction modulo the period. This is [homometry](https://arxiv.org/abs/0808.0094). Sample a starting position uniformly. The joint distribution of the two binary indicators agrees at every lag, since their marginals and the number of jointly incompatible pairs agree. The number of consecutive incompatible triples is one in A and zero in B. This compares the input patterns. Pair statistics measured along the resulting random walks need not match.

| Pattern | Catch-up parameter $v$ | Outcome per actual transfer |
|---|---:|---|
| A | 3.98196442 | First site gains about 0.001290 moves on the second |
| B | 4.17406812 | Shared count, both sites keep advancing at the same net rate |

This is a different claim from the [earlier five-site comparison](KIT_AXIS.md#can-a-five-site-relationship-change-the-decision). Here all pair separations agree. We do not assert agreement of every proper subset.

### Making the mismatches arbitrarily sparse

Replace every listed index $i$ by $mi,\ldots,mi+m-1$. Take $m\ge7$, $h=2^m$ and period $L=256h^2$. There are $6m$ mismatches. All ordered differences now have the form $m(i-j)+a-b$ for the same multiset of within-block offsets $a-b$. Pair statistics still coincide exactly. Both patterns have four runs of mismatches and four runs of matches, each of length at least $m$. Every window of at most $m+1$ positions has at most one transition. The number with each possible transition position and direction is identical. The two constant-window counts also agree by the total number of each symbol. Thus **any fixed bounded window eventually has exactly the same distribution** for both patterns.

Nevertheless $v_A<2/3$ and $v_B>4$ for all these periods. At $m=7$ there are 42 mismatches in 4,194,304 positions. The bounds give $v_A<0.655$ and $v_B>4.77$. The A pair's first site keeps more privately. The B pair has a better score with two founders and a worse one with three, since

$$
 S_2(v_A)<3/7<3s_B/2,\qquad S_3(v_A)>19/48\ge4s_B/3.
$$

We obtain this reversal with no adjustable price. Increasing $m$ sends the mismatch fraction to zero. This is a limit of long-budget comparisons for each finite period. An experiment that ends before it encounters a rare block need not see the effect.

### Why one extra long run matters

Here $P>2^L$ so $v>0$. Put $\tau_i=b_i/v$ and $w_i=(6\tau_i-1)/7$. The recurrence maps the preceding value $w$ to $w/4$ at a match and $2w+1$ at a mismatch. Their full-period composition has slope $2^L/P<1$ and nonnegative intercept, so the periodic values are nonnegative. Consecutive mismatches amplify the effect of earlier ones. A run of $k$ mismatches increases $w$ by $(2^k-1)(1+w)$.

Call the sum of all these increases $J$. The decreases at matches sum to the same $J$ by periodicity. Summing the pre-update values separately on matches and mismatches gives $4J/3$ and $J-6m$. Since the average of $\tau$ is $1/v$,

$$
 v=\frac{18L}{3L+49J-126m}.
$$

A starts with $3m$ mismatches, so $J_A\ge h^3-1$. B has run lengths $2m,2m,m,m$. The intervening match lengths are $4m,m,m,L-12m$. The periodic starting values at its four runs are at most $1,1,2,1$ respectively. Indeed starting at most one, the first run takes the value below $2h^2$, then the long match block divides by $h^8$. The next run and division by $h^2$ give at most two. A run of length $m$ followed by at least $m$ matches sends any value at most two below one for $h\ge4$. This interval is preserved over a full turn and contains the unique periodic fixed point. Hence $J_B\le4h^2+5h$. Substitution using $0\le m\le h$ and $h\ge128$ gives the claimed strict bounds.

## What was checked

Run the following with Python 3.10 or later and, for Lean, in a Lean 4.36.0 environment with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Pass the file by path if needed.

```sh
python3 -B kit_register.py
lake env lean -j1 -DwarningAsError=true KitRegister.lean
```

The 21 Lean results include the ordered-difference permutation, its preservation under block substitution and modular reduction, drift identities, the four-run estimates, threshold separation from the gain bounds, strict repair identity, score comparisons and the ascent to the first shared count given the rate laws. The random-walk asymptotics, reduction to the periodic recurrence, biological interpretation and search process are written arguments.

Two independent formulas with exact rational arithmetic agree on all 2,046 words of lengths 1 through 10, including 102 zero-speed cases. The checker verifies all 9,217 directed single-mismatch repairs there, both examples at 256, two paths at 38 and sparse statistics at eleven block sizes up to 32. The larger examples use bounds for the rates and sparse counts for the input words. The program does not evolve a trillion-step system or establish practical mixing times.
