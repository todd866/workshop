# Can competition close the last private route to a shared count?

[Lean steps](KitBond.lean) · [Exact check](kit_bond.py) · [Continuous population calculation](bond_window.py) · [Earlier model with matching slots](KIT_WEAVE.md)

Two producers have separate stores and one local tray each. They can deliver privately or use a joint outlet. No one compares totals, matches storage slots or rewards synchrony. Selection pays only for net packets delivered. The new question is whether the producers ever give up their private outlets altogether.

**An intermediate strategy can change which population takes over and then disappear.** At one quarter assortative pairing, a rare fully joint type loses to independent producers. Include a type that splits its capacity equally between private and joint delivery. From any strictly positive shares of the three types, the fully joint type takes over. Its two local records then count exactly the same changes, even from different starting heights.

Two limits matter.

* Charging for unsuccessful attempts can reverse the entire ordering. A trial must specify what consumes its scarce resource.
* Without a perfectly joint type in the starting distribution, exact copying cannot make one. In a continuous example the typical duration of uninterrupted agreement grows linearly with selection rounds, even though each finite generation still slips eventually in the unlimited-stock limit.

These statements concern a prepared stochastic system and an explicit inheritance rule. A possible joint reaction is supplied. Selection determines whether it becomes exclusive.

## From reversible moves to output

Let $a,b\in[0,1]$ be inherited fractions of capacity assigned to private delivery. The joint capacity is $k=2-a-b$. Either member can contribute to it. Each has its own stack of inputs with one possible tag per packet and its own stack of outputs with two possible tags per packet. All tags have equal energy. The tray is empty or carries one untagged packet. Start with more than $m$ packets in each stack for any comparison of $m$ steps. The two initial heights need not agree.

| Move | Weight summed over choices | Reverse weight at the other end |
|---|---:|---:|
| Load one empty tray from its input | 1 | 1 |
| Deliver from the first tray to its output | $a$ | $a/2$ |
| Deliver from the second tray to its output | $b$ | $b/2$ |
| Deliver from both full trays to their respective outputs | $k$ | $k/4$ |

A private delivery chooses either tag with weight $a/2$ or $b/2$ per choice. The joint delivery chooses one of four pairs with weight $k/4$ each. Reversal removes the actual top tags. It need not know how those packets arrived. Each labelled edge has reciprocal weight. The extra tags give more ways to move forward. Finite prepared stacks supply that asymmetry. There is no stationary net current on the closed finite graph. The stochastic update itself does not have a deterministic inverse.

Compare two ways to spend resources on this same graph.

1. At a **move**, choose an available labelled edge in proportion to weight. The stationary measure on a finite connected component is proportional to weighted degree.
2. At an **attempt**, give each edge probability equal to weight divided by five. Spend the remaining probability doing nothing. The row sum before division is at most four at the base weights. On a finite component the stationary measure is uniform over labelled states.

The sample budget is external. No producer consults it. We report net output per move, $W$, or per five attempts, $J$, so $J/5$ is the per-attempt rate. The long-run calculations use the interior walk, equivalently a limit with increasingly large prepared stocks. Positions of the trays stay bounded, so net loads and net deliveries have the same limiting rate.

### What becomes a clock?

For each producer, net loads equal net deliveries plus the change in tray occupancy. At $a=b=0$ every delivery or reversal changes the two output heights by the same signed unit. The total net loads therefore differ by at most two, or one from initially equal tray occupancies. The producers can count locally by adding or removing their own output packets. Only differences from a local reference are shared. The common count can retreat. A record of first crossings would need its own memory.

For comparison, fix any $a+b>0$ at base weights. A single private delivery **or its reverse** breaks exact agreement of the two changes at that step. For $P_m$ the probability of no such event throughout the first $m$ moves and $s=a+b$,

$$
1-ms/2\le P_m\le(1-s/8)^m.
$$

Indeed the private weight is between $s/2$ and $s$, and the total weight between two and four, in every tray state. Iterate those bounds. This concerns uninterrupted agreement. Two slips can undo one another.

Even the **final** difference escapes any fixed band in probability for fixed $s>0$. Condition on the whole tray path. At a site with positive private fraction $a$, each single-tray flip independently uses the private route with probability $a/(2+a)$ upwards and $a/(1+a)$ downwards. Labels do not affect future tray weights. The number of flips at this site grows linearly almost surely since its conditional probability per move is at least $1/4$ (apply the bounded martingale difference law). At least half have one direction. After conditioning on all remaining route choices, the output difference contains a signed binomial variable of that size. Its largest atom tends to zero by Stirling's formula. Interchange the producers if only $b$ is positive.

## Four rows determine the returns

Use tray order $00,10,01,11$ with the first bit for the first producer. Multiply weights by four to avoid fractions. The off-diagonal matrix is

$$
R=\begin{pmatrix}
0&4+2a&4+2b&k\\
4+4a&0&0&4+2b\\
4+4b&0&0&4+2a\\
4k&4+4b&4+4a&0
\end{pmatrix}.
$$

Let $d_i$ be its row sums, and $p_i$ the principal cofactors of $\operatorname{diag}(d)-R$. The positive loading edges connect the four states. The cofactors give positive weights by the directed spanning tree formula, or by the finite balance equations and positivity of their sum. They satisfy $pR=p\operatorname{diag}(d)$. Attempt weights are proportional to $p_i$ and move weights to $p_i d_i$. Occupation averages converge from every start, including in the periodic case, by finite-state recurrence. From the signed loading weights define

$$
N=(p_0-p_1+p_2-p_3)/4,\quad D=\sum_i p_i d_i/16,\quad E=\sum_i p_i/4.
$$

Then $W=N/D$ and $J=N/E$. The second producer earns the transposed entry. The [Lean file](KitBond.lean) expands the balance and rate polynomials. The [exact checker](kit_bond.py) independently evaluates the minors.

| First producer's $W$ | Joint $0$ | Half $1/2$ | Private $1$ |
|---|---:|---:|---:|
| Joint | $1/15$ | $399/8203$ | $11/336$ |
| Half | $563/8203$ | $55/1036$ | $194/4905$ |
| Private | $15/224$ | $262/4905$ | $1/24$ |

A private producer facing a joint partner earns slightly more than two joint partners earn individually. The joint partner pays for that advantage. For instance $15/224-1/15=1/3360$.

## When the intermediate type changes the outcome

Draw a focal type $x$ from distribution $\mu$. With probability $r$ give it a partner of its own type, as with a clone. Otherwise draw independently from $\mu$. This defines a symmetric law of pairs even for continuous types. Assign expected receipts

$$
F_\mu(x)=rW(x,x)+(1-r)\int W(x,b)\,d\mu(b),\qquad
d\mu'(x)=F_\mu(x)\,d\mu(x)/\bar F_\mu.
$$

Copies inherit the capacity fraction. Each round prepares fresh stocks and forms new pairs. This is deterministic proportional selection in an infinite population. In particular, assortment is supplied. The model does not derive reproduction or provide protection against loss of rare types in a finite population.

For just joint and private types let $p$ be the joint share. Direct subtraction gives

$$
3360(F_\mu(0)-F_\mu(1))=84r+(1-r)(29p-30).
$$

Thus a positive advantage at the private endpoint requires $r>5/19$. A private mutant gains at the joint endpoint when $r<1/85$. At either equality the endpoint comparison ties. For $r=1/4$ the dividing share is exactly $2/29$. Below that, the joint type disappears in the two-type limit.

Now allow the half type at any positive initial share. For $r=1/4$:

* Against **each** random background $0,1/2,1$, the half type beats the private type by more than $1/800$ after including the clone component.
* Against backgrounds $0,1/2$, joint beats half by more than $1/20000$. Against background 1 its disadvantage is less than $1/500$.

Payoff differences average linearly over the background. The private-to-half frequency ratio contracts geometrically since the difference is uniformly positive and payoffs are positive and bounded. Hence the private share tends to zero. Once it stays below $1/1000$, joint beats half uniformly. The half-to-joint ratio now contracts too. Joint takes over, even from initially negligible frequency. No staging of arrivals is necessary. At the same $r$ under the attempt budget, private beats both other types by more than $1/250$ in $J$ against each background. It takes over from any positive share.

This is selection at two levels in a restricted sense. The clone component compares homogeneous pairs, and the random component lets a private member exploit a partner. There is neither a bonus for agreeing nor an assigned value for keeping a clock.

## Let the rotors affect the next move

On a load, turn a private rotor by $\omega_i$, unwinding it on unloading. The initial phases and increments can be arbitrary and different. Multiply every joint edge by $1+e\cos(\phi_1-\phi_2)$, with $0\le e\le10^{-6}$. The phases are unchanged by delivery so the edge remains reciprocal. This makes the next choice sensitive to a relative phase. Nothing requires equality of the angular positions. Local positions can be restored from current phases and signed load counts. At zero modulation observing the whole tray history leaves independent uniform initial offsets independent. At nonzero modulation it can disclose something about them.

For the three strategies and $m\ge200000$, the three-type winners above survive even from arbitrary initial trays and phases. The following estimate is uniform over that preparation, so it also allows fresh choices of phase distributions in successive generations.

Let $l_i=4(-1)^i$ in row order starting at zero. For each ordered pair of strategies the exact checker solves

$$
(\operatorname{diag}(d)-R)h=l-Wd
$$

with $h_0=0$, and verifies $\max h-\min h\le2$. Thus the expected signed load plus the change in $h$ is $W$ in every row. Under modulation one entry of that row may change by $\delta$, of magnitude at most $e$ times the unperturbed entry. On that joint edge the load is zero. The change in the adjusted mean is $\delta(h_j-h_i-W)/(d_i+\delta)$, of magnitude at most $3e$ since the unperturbed entry is at most the new row sum. Sum conditional means, telescope $h$ and pay one more unit for the final occupancy. The expected normalised delivery differs from $W$ by at most $3e+3/m$.

For attempts replace $Wd$ by the constant vector $4J$. The same span bound holds. The changed entry has size at most $8e$ in absolute difference. Scaling the expected gain by five gives error at most $4e+15/m$ including the final corrections. Twice each corresponding error is smaller than the relevant margins, including the joint versus half comparison with private share below $1/1000$. All expected receipts remain positive. For the two-type direct invasion test, $-1/2240$ at the private endpoint also keeps its sign. The exact dividing frequency $2/29$ pertains to the unperturbed long-run rates.

This is a finite-budget robustness result for weak modulation. The tray mechanism works even at $e=0$. It does not establish that the selection advantage requires oscillations.

## How the hardware comparison can reverse

At $a=b=0$ the two trays may load in either order. A more restrictive controller permits only $00,10,11$, with the same weights on the remaining edges. The reversible path through $10$ specifies a loading order. Its stationary attempt weights are proportional to $(10,7,4)$. At base weights, charge one unit per realised move plus $c/5$ per attempt, $c\ge0$. The long-run return per unit cost is $1/(1/W+c/J)$ since both counts refer to the same transitions.

| Pair | Per move | Per five attempts | Per unit cost |
|---|---:|---:|---:|
| Independent | $1/24$ | $1/7$ | $1/(24+7c)$ |
| Joint, fixed order | $3/41$ | $1/7$ | $3/(41+21c)$ |
| Joint, either order | $1/15$ | $1/6$ | $1/(15+6c)$ |

Flexible order wins among these three precisely for $c>4/3$. This is a comparison of scheduling constraints. There is a stronger control if the hardware can load both trays in one action, with forward and reverse weights one. Keep only $00,11$ and the joint delivery edge. The stationary attempt weights are proportional to $(2,1)$, giving $W=1/6$ and $J=1/3$. That simultaneous device beats the other three on either budget. A claim that flexibility always wins would be false.

## Allow every intermediate fraction

Use base weights and limiting payoffs throughout this section. For $U=W$ or $J$, the score difference between focal types $x,a$ with random background $b$ is

$$
G(x,a;b)=r[U(x,x)-U(a,a)]+(1-r)[U(x,b)-U(a,b)].
$$

There are distinct tests for resisting a small change, eliminating a large change, and approaching zero by successive improvements.

| Test | Per move $W$ | Per five attempts $J$ |
|---|---:|---:|
| Joint resists every positive private mutant in an otherwise joint population | $r\ge1/4$ | $r\ge49/59$ |
| Joint has a strictly positive advantage against every $a>0$ for every $0\le b\le a$ | $r>5/19$ | $r\ge49/59$ |

In the first row, resistance means a strict comparison at the resident endpoint. For necessity, the derivative of the mutant advantage at zero has the sign of $216(1-r)-648r$ for $W$ and $196(1-r)-40r$ for $J$. In the second row for $W$, the obstruction at equality is $a=b=1$. Larger $r$ preserves the comparisons by linearity and the strict superiority of $U(0,0)$ to $U(a,a)$.

At $r=1/4$ for $W$, any decrease from $a>0$ to $x\in[a/2,a)$ wins against $a$ at **both** endpoints of their two-type competition. From $0<a\le1/2$ any decrease including to zero wins. Consequently a pairwise route to exact sharing needs at most two substitutions. For $J$ at $49/59$ any decrease wins at both endpoints. This analysis allows the variants to be supplied and does not assume a particular mutation generator.

### How to check the continuous inequalities

The Python check uses exact rational coefficients, not signs on a sampled grid. For each payoff the minors and balance identities have degree at most four in either variable, so five distinct inputs on each axis suffice to check the polynomial identities. Values outside the physical square are only for interpolation.

Clear the positive denominators in $G$. For the second row substitute $b=at$ with $0\le t\le1$. For the substitution comparisons use $x=at$, taking $b=a$ or $b=x$ and mapping the specified rectangles affinely from the unit square. Each cleared product has at most three factors, total degree at most 12 before substitution and degree at most eight in $t$ afterwards (at most two factors involve $t$ in these comparisons). For a polynomial $P$ on the square form

$$
(1+u)^{12}(1+v)^8P\left(\frac u{1+u},\frac v{1+v}\right).
$$

The checker recovers all 117 coefficients by forward differences. Nonnegative coefficients give the sign throughout the interior. Strictly positive terms on the appropriate faces give the edges, using the leading coefficient at an endpoint mapped to infinity. The first-row test uses the analogous degree-eight one-variable calculation. The zero constant and linear terms at its threshold still allow strict resistance because the higher coefficients are positive. See `check_continuum` for the individual boundary checks.

## No exact type at the start

Consider the move budget, $r>5/19$, an initial probability density continuous and positive at zero, and no atom at zero. The evolving law concentrates near zero. More precisely, writing $A_g$ for a sampled private fraction after $g$ rounds,

$$
gA_g\ \Rightarrow\ \operatorname{Exp}(\kappa),\qquad
\kappa=(12r-3)/20,\qquad
g\,\mathbb E A_g\to 1/\kappa.
$$

**Concentration.** Fix $\eta>0$. The second-row inequality for $W$ on $\eta\le a\le1$, $0\le b\le a$ is uniformly strict by compactness. By uniform continuity it still holds with half the margin if zero is replaced by any $x$ in a sufficiently small fixed interval at zero, and if $b\le a+\delta$ for some uniform $\delta>0$. Use this same interval of small types throughout. It has positive mass at every finite generation.

Starting from the top, split $[\eta,1]$ into finitely many strips of width at most $\delta$. The mass ratio of the highest strip to the small interval contracts geometrically. Indeed every small type earns uniformly more than every type in the strip, and all payoffs are positive and bounded above. Once that strip has vanishing mass, its contribution to the next strip's comparison is uniformly negligible. Repeat downwards. Thus for every fixed $\eta$ the mass above it decays exponentially after a finite transient.

**Scale.** The positive rational function $W$ and its first derivative in each argument are continuous on the compact square. Consequently $F_{\mu_g}$ and its first derivative converge uniformly to those of $F_\infty(x)=rW(x,x)+(1-r)W(x,0)$. At zero the two derivatives of the diagonal and unilateral terms are $-3/100$ and $1/100$. Since $F_\infty(0)=1/15$, its negative log slope is $\kappa$.

Divide the density before normalisation by $\prod_{j<g}F_{\mu_j}(0)$. At $x=z/g$ the remaining product of ratios tends to $e^{-\kappa z}$ by the mean value theorem and Cesàro averaging of the log slopes. On some fixed interval at zero the ratios have product bounded by $C e^{-\kappa gx/2}$ from the eventual uniform slope bound. The initial density is bounded there. Dominated convergence after rescaling gives the exponential law and first moment conditional on this interval. Its complement has exponentially small probability, so the same conclusions hold for the full distribution.

### The duration of an uninterrupted common count

Draw a new pair from generation $g$, use any fixed starting trays and let $T_g$ be the first private delivery or reversal. For the same continuous population and any fixed $c\ge0$,

$$
\boxed{\displaystyle
\Pr(T_g>\lfloor cg\rfloor)\ \longrightarrow\
r\,\frac{\kappa}{\kappa+2\lambda c}
+(1-r)\left(\frac{\kappa}{\kappa+\lambda c}\right)^2,
\qquad \lambda=17/60.}
$$

For the proof, take private fractions $a=x/g$, $b=y/g$ with bounded $x,y$. At each step condition the next move on using a nonprivate edge, forming a new row-normalised chain on the same four trays. Its path law times the product of the original one-step survival probabilities gives the original probability of an uninterrupted path. This change of law conditions one row at a time and does not condition the entire path in advance.

The new transition matrices converge to the base joint chain. For any positive $c$, occupation fractions in $\lfloor cg\rfloor$ moves converge in probability to that chain's stationary move weights. To see this, empirical incoming and outgoing counts differ by at most one at each state. The empirical incoming counts divided by length differ from their conditional sums divided by length by a quantity with mean square at most the reciprocal length. Every subsequential limit of the occupation vector must therefore solve the limiting stationary equations, which have a unique probability solution.

At zero the stationary proposal weights are $(1/3,1/4,1/4,1/6)$. Multiply by row totals $(10,8,8,16)$ and normalise to obtain the move weights. The coefficients of $a$ in the private weights are $(2,4,2,4)$ in the scaled matrix. Averaging the ratio to each row total under the move weights yields

$$
\lambda=\frac{2/3+4/4+2/4+4/6}{10/3+8/4+8/4+16/6}=\frac{17}{60}.
$$

By symmetry the coefficient for $b$ is the same. The sum of log survival factors converges in probability to $-c\lambda(x+y)$ since the total quadratic error is $O(g^{-1})$. The product is bounded by one, so its expectation converges too. The argument works along every converging sequence of bounded $x,y$, giving uniform convergence on compact sets. The scaled trait laws are tight. In a clonal pair the two scaled values coincide, while the random pair has two independent exponential limits. Integrating the conditional limit gives the displayed formula. For $c=0$ it is immediate.

In particular the typical uninterrupted window grows in proportion to the number of selection rounds. This is a quantile statement. The clonal term has a long tail, and the limiting rescaled mean waiting time is infinite. Every finite generation in the example has a private event eventually with probability one in the interior model. For any fixed finite observation budget the chance of such an event tends to zero as selection continues.

### Numerical control

For $r=1/2$, uniform initial traits and $m=g$, the limiting intact probability is $9567/58136$, about 16.456%. The [numerical check](bond_window.py) evolves a population on the midpoints of cells with edges $(i/n)^2$. It computes survival by powering the tray matrix with all private transitions removed **without renormalising**. This directly tests the probability calculation. No oscillator trajectory is sampled.

| Rounds | 96 cells | 192 cells | $g$ times mean fraction, 192 cells |
|---:|---:|---:|---:|
| 32 | 18.6845% | 18.6889% | 5.5244 |
| 128 | 16.8926% | 16.9090% | 6.3136 |
| 512 | 16.4221% | 16.4864% | 6.5903 |
| Continuous limit | | 16.4562% | 6.6667 |

A fixed grid eventually runs out of smaller fractions. The numerical comparison checks finite rounds only.

## Reproduction and scope

Use Lean 4.36.0 with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` on the search path and Python 3.10 or newer with the standard library.

```sh
lean -j1 -DwarningAsError=true KitBond.lean
python3 -B kit_bond.py
python3 -B bond_window.py
```

The 22 Lean statements check the row balances, return polynomials, count identities, selection and robustness inequalities, survival bounds and limiting constants. The rational polynomial checks and finite correctors run separately in Python. The stochastic lift, asymptotic population analysis and limiting window law are written arguments. The three-strategy robustness statement uses finite budgets. The continuous law uses limiting unmodulated payoffs at each generation before increasing the generation count.

This is a clock shared through one available pair reaction. The result removes aligned storage slots and a prescribed pace. It still assumes a graph of possible moves, prepared stocks, a rule for sampling moves, and externally counted reproductive rounds. It neither derives a physical arrow of time nor explains how the pair reaction or inheritance first arose. An extending network would also have to make different pairs' counts compatible.
