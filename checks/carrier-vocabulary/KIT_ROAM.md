# Can a population keep a rule while losing the switch that discovered it?

[Lean steps](KitRoam.lean) · [Finite checks](kit_roam.py) · [Carrier model](https://github.com/todd866/workshop/blob/9c34941e2f07cc63ca050e29a176d6feebca56bf/checks/carrier-vocabulary/KIT_VOCAB.md)

A population can acquire an eight-decision rule in one inherited bit change, keep that switch for a very long time, and still have almost no preference for the switch at equilibrium. **The pathway to a successful behaviour can be much more specific than the ways of maintaining it.**

Here is a finite example. Start all 4,096 founders with a direct table that always permits exchange. Each proposed mutation resolves before the next one appears. Count proposals, including those that fail.

| Event | Probability |
|---|---:|
| The first change of resident behaviour installs the protective rule by proposal 5 billion and preserves that rule and its switch through proposal 1,005 billion | above 99.99999% |
| With the original wiring frozen, the rule is reached by proposal 5 billion | below $4\times10^{-11}$ |
| With all fitnesses equal, the first change of resident behaviour installs the rule, with no deadline | below $1.13\times10^{-10}$ |
| A decoder at equilibrium has a single bit for the rule, even conditional on expressing it | $15/32767$, about 0.046% |
| The resident at equilibrium expresses the rule | above $1-10^{-16}$ |

The first row concerns an entire interval of resident states. The last two rows concern the limiting distribution. The decoder can take much longer than the displayed interval to approach that distribution. No estimate here treats a proposal as a second or a generation.

## Resource competition

Use the linked two-carrier model in groups of 256 sites. Each starts with its own loop and an empty stack. Two distinct sites receive carriers. Reciprocal moves deposit and remove tagged packets. Equal-height sites can exchange outlets with mutual consent. A site has 15 possible stack words, the binary words of lengths zero through three. A table $b$ has one bit per word, with one meaning refuse. Run a **clonal** group at equilibrium in its reachable class, freeze the outlets and ask whether a uniformly chosen site has a carrier on its circuit. Give the founder reproductive weight

$$W(b)=1+\Pr_b(\text{site has access})-f|b|.$$

Here $|b|$ counts refusals. The weight uses the exact ensemble average. It supplies a resource advantage and a cost, with no term for synchrony or for the encoding. Compare $O=0$ with $C$, the rule refusing exactly the eight full stacks. For $0.0384\le f\le0.0385$, including $1/26$, the verifier finds positive weights and

$$W(O)<0.988W(C),\qquad W(b)<0.990W(O)\quad (b\ne O,C).$$

The 270 count profiles cover all 32,768 tables by symmetry within heights. The endpoint inequalities extend by affinity in the fee. The probability of a circuit spanning all sites in a fresh group goes from 0.00129735 under O to 0.16484956 under C. On that circuit local packet counts differ by at most two. They can reverse and saturate. Even C usually produces several circuits. The result concerns a rule improving the chance of a common count.

## Two kinds of heritable change

Each founder has a decoder $B$, an invertible binary matrix of size 15, and a stored string $x$. The expressed table is $Bx$. Initially $B=I$ and $x=0$. Each proposal independently chooses with equal probability to

* flip a uniformly chosen bit of $x$, or
* add column $j$ to column $i$ for a uniform ordered pair $i\ne j$, keeping $x$ fixed.

Both proposals are involutions. One mutant enters a resident population of size $M$. Choose a parent proportional to weight and independently a uniformly random individual for replacement, allowing self-replacement. Continue to extinction or fixation, then propose again. All references to retention concern the resulting unanimous checkpoints. Unsuccessful mutants can appear between them.

For mutant-to-resident weight ratio $r$, the up/down probability ratio at any interior mutant count is $r$. The increments of the eventual fixation probability therefore have ratio $1/r$. Normalizing their sum to one gives the one-mutant probability

$$F_M(r)=\left(\sum_{j=0}^{M-1}r^{-j}\right)^{-1}.$$

This increases with $r$, equals $1/M$ at neutrality, exceeds or equals $1-1/r$ for $r>1$ and is at most $r^{M-1}$ for $r<1$. The code uses the exact geometric sum.

While the population expresses O, invertibility forces $x=0$. Every wiring edit is neutral. When C is the first behavioural substitution, a column must equal C, and $x$ becomes the unit vector at that column. Any single data flip then changes behaviour. A wiring edit targeting that column also changes behaviour because the added column is nonzero. Thus **every consecutive residence at C after this discovery preserves the exact same switch**, even while other columns change.

## How long until a useful switch appears?

Track any nonzero target $v$ in the moving basis by $z=B^{-1}v$ and let $k$ count its ones. Adding column $j$ into $i$ changes only $z_j$, adding $z_i$. Conditional on a fixed neutral wiring edit, the weight transition matrix $Q$ has

$$Q_{k,k+1}=k(15-k)/210,\qquad Q_{k,k-1}=k(k-1)/210$$

with the remainder on the diagonal. The initial weight of C is eight. Solving the absorbing first-step equations for arrival at one gives a mean of 35,850.0052 fixed wiring edits. This includes neither rejected proposals nor the final bit mutation.

For a deadline, continue a virtual population at O, allowing only neutral wiring substitutions. Mark a proposed data flip if it would express the target and its independent uniform fixation draw is below $a$, a lower bound for that target's fixation probability. In weight one exactly one bit works. The matrix for one proposal without a mark is

$$T=I+(Q-I)/(2M)-a e_1e_1^\top/30.$$

The chance of no mark by proposal $t$ starting at weight $k$ is $(T^t\mathbf1)_k$. Couple the virtual process to the actual one until the first behavioural substitution. A mark guarantees success by then unless an inferior behaviour fixed first. An earlier fixation of C already counts as success.

For $M=4096$, $t=5\times10^9$, $h=10^{12}$ and $a=0.012$, the sum of the following three upper bounds is below $10^{-7}$.

| Failure event | Upper bound | Approximate value |
|---|---|---:|
| No virtual mark | $(T^t\mathbf1)_8$ with upward rounding | $5.43\times10^{-8}$ |
| An inferior first change before the deadline | $tF_M(0.990)/2$ | $3.35\times10^{-11}$ |
| After success, leaving C by $t+h$ | $(t+h)F_M(0.988)$ | $4.09\times10^{-12}$ |

Only data flips can change O, giving the factor of one half. With frozen identity wiring every path to C first needs an inferior change. Under neutral fitness, the next fixed proposal has equal chances to be a data flip or a wiring edit. The probability vector $u$ for a given target to be the first behavioural substitution solves $(2I-Q)u=e_1/15$. For C this gives $u_8=9195235961580/81969227121877012033681$.

The separation persists as $M$ grows if $t/M\to\infty$ and $\log(t+h)=o(M)$. Indeed, the finite weight walk has bounded mean hitting time of one uniformly in starting weight. Each fixed wiring edit costs $2M$ proposals in expectation. At each arrival at one, the very next proposal marks with probability $a/30$. After failure restart from the resulting weight. Thus expected proposals to a mark are $O(M)$, so Markov's inequality controls the missed deadline. Both exit terms vanish exponentially up to the subexponential horizon factor.

## Why equilibrium forgets

Proposals are symmetric, and $F_M(r)/F_M(1/r)=r^{M-1}$. Detailed balance gives the stationary law at proposal checkpoints

$$\pi(B,x)\propto W(Bx)^{M-1}.$$

Every proposal has positive fixation probability. Column additions generate all binary bases by elimination, including swaps via three additions. Bit flips connect all strings. Rejections supply self-loops. The finite chain therefore converges to this unique law. For each fixed behaviour, every decoder supplies exactly one stored string. So the conditional decoder distribution is uniform, even when that behaviour is C. Each column is uniform among 32,767 nonzero vectors, and two columns cannot both be C. This gives the exact switch probability $15/32767$. The chance of a behaviour other than C is at most $32767(0.988)^{4095}<10^{-16}$.

At every checkpoint from $t$ through $t+h$, the event that some column equals C gives a total variation distance from equilibrium above 0.9995. Loss of the original switch requires an excursion away from C. Equilibrium rarity does not imply rapid loss in a single lineage.

[KitBasis](https://github.com/todd866/workshop/blob/f787b30f076209fc1f5188c0429d3c55b09ff727/checks/carrier-vocabulary/KIT_BASIS.md) allows mutations to coexist in a deterministic population. There, descendants can change back while neighbouring types still reproduce. Here, each proposal resolves before another appears. The uniform decoder marginal holds for **any** positive fitness function of behaviour alone in this symmetric fixation model, including the original fee $1/48$. Thus even at a common fee the two inheritance processes have different limiting predictions.

## Control with many winning rules

At $f=1/48$ exactly 64 tables improve on O. All allow the empty word and refuse all full words, with six unconstrained intermediate decisions. They have weight above $1.025W(O)$ and spanning probability at least that of C. All remaining alternatives to O are below $0.988W(O)$. Here we bound entry and retention in the set, allowing the particular rule and switch to change.

Take $M=2048$ and mark all 64 targets in the same virtual path with $a=1/41$. In a block of $L=5,000,000$ proposals write $p_k=1-(T^L\mathbf1)_k$. If $Z$ counts distinct targets marked, its expectation is at least $64\min_k p_k$. Conditional on the first mark, at most seven targets including the first can be columns. They belong to the span of C and six intermediate singletons, and columns are independent. For at least 57 remaining targets the weight is at least two. Future draws are fresh, and the remaining time is at most a block. Consequently

$$\Pr(Z>0)\ge\frac{64\min_k p_k}{7+57\max_{k\ge2}p_k}>0.14936.$$

This bound is uniform in the starting decoder. Repeating the conditional miss bound for 60 blocks needs no independence between targets. For $t=60L$ and $h=10^9$, subtract $tF_M(0.988)/2$ and $(t+h)F_M(40/41)$ for the two possible exits. The resulting probability of success and retention exceeds 0.9999. In the neutral control the probability of first entering any winner on the first behavioural change is $\sum_{j=0}^6\binom6j u_{8+j}<4.21\times10^{-10}$.

## Reproduce and interpret

Use Python 3.11 or later with [kit_vocab.py](https://github.com/todd866/workshop/blob/9c34941e2f07cc63ca050e29a176d6feebca56bf/checks/carrier-vocabulary/kit_vocab.py) alongside the script. Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
python3 -B kit_roam.py
lake env lean -j1 -DwarningAsError=true KitRoam.lean
```

Python checks the finite counts, rational linear solves and fixation bounds. Matrix powers use integer arithmetic with rounding outwards to multiples of $10^{-40}$ at each nonnegative product. The upper survival bound gives the lower hit bound and conversely. All comparisons precede rounding for display.

Thirteen Lean statements cover column operations, fixation identities and inequalities, stationarity given detailed balance, equal decoder mass and scalar probability comparisons. The stochastic coupling, irreducibility, rank argument and asymptotics are written proofs. The model supplies the mutation schedule, cost, free decoder storage, equilibrium sampling and directional reproduction. Only the carrier moves and proposed edits have the stated local reversibility. No physical arrow of time, biological origin or universal oscillator synchrony follows.
