# When does protecting an inherited rhythm pay?

[Collective signs](CLOCK_RAY_CHORD.md) · [Reversible writes](CLOCK_RAY_MOSAIC.md) · [Lean](RayShield.lean) · [Exact checks](check_ray_shield.py) · [Index](README.md)

A single path already transmits a collective phase sign correctly three times in four. In a range of environments **no private array of independent paths improves its net return, yet two receivers can each gain by sharing one spare**. Redundancy can become useful after a signal already propagates. The protection mechanisms are available options in this model. Their spontaneous origin remains open.

## A load that pays after transmission

Take a fair sign $X$ carried by an existing phase relationship on a known row. Before meeting a later partner, the receiver must commit to a sign $A$. The partner's sign $Y$ equals $X$ with probability $1-q$ and otherwise reverses. This change is independent of path errors. Assume $0\le q\le1/2$. Each of $m$ private paths reports $X$ independently flipped with probability $0<p<1/2$. No receiver has another source of information about $X$ or $Y$.

The two unit signals enter a balanced mixer. The accessible output has power $(A+Y)^2/2$, either two or zero. The other port takes the rest. In units of two, the reward is one for agreement. Charge $c>0$ per installed path per trial, including idle capacity. With sign error $e$ the return above common costs is

$$W(m,e)=1-q-(1-2q)e-cm.$$

This is a relative resource account. The source, reference, restoration power, mixing and downstream load are supplied. A higher return can confer a share advantage under proportional allocation of positive returns. There is no assumption that learning or fabrication is free in nature.

## A reversible front end and a decision

In an ideal classical signal model split one unit amplitude into $m$ equal amplitudes $1/\sqrt m$ with the other inputs initially zero. Complete that unit vector to an orthogonal basis. Apply random sign flips and undo the splitter. For $j$ flips the first amplitude is $X(1-2j/m)$. The remaining ports carry total power $4j(m-j)/m^2$. The mixing is reversible given all ports and flips. Neither the random environment nor the final decision is reversed here.

For a first amplitude $C$ in $[-1,1]$, mixing against a unit reference and testing $(1+C)^2/2>1/2$ reads its sign away from ties. This implements majority with a tie convention. The later load uses a restored unit signal. Under equal priors the likelihood ratio for a word with $k$ positive signs is $((1-p)/p)^{2k-m}$. Choosing the more likely sign maximises expected reward even among randomised decisions using all private reports. At $q=1/2$ any decision is equally good before costs.

If the receiver feeds $C$ directly into the later mixer, the expected accessible power is

$$\frac{1+(1-2p)^2+4p(1-p)/m+2(1-2q)(1-2p)}2.$$

It falls with $m$. The threshold and restoration change the value of protection. If all errors are identical across paths, majority also gives no improvement.

## The private optimum and a barrier

Let $e_m$ be majority error with half weight on ties. Symmetry gives $e_{2r+2}=e_{2r+1}$ in expectation. For a gain from adding two paths only the two central counts of the first $2r+1$ can change the verdict. Subtracting the probability of spoiling a narrow win from the probability of repairing a narrow loss gives

$$g_r=e_{2r+1}-e_{2r+3}=\binom{2r+1}{r}[p(1-p)]^{r+1}(1-2p).$$

The successive ratio is $2(2r+3)p(1-p)/(r+2)<1$. A pair pays exactly when $(1-2q)g_r>2c$. This gives the global optimum by the first failed strict comparison, including a tie at equality. Every single addition from an odd count to an even count loses $c$. A process accepting only individually profitable single additions gets stuck at one.

With $p=1/4$ and $c=1/64$ the optimum moves as follows.

| Partner reversal probability | Best private path count | Return |
|---|---:|---:|
| 0 | 7 | 3359/4096 |
| 1/4 | 3 | 5/8 |
| 1/3 | 1 or 3 | 109/192 |
| 1/2 | 1 | 31/64 |

The comparison requires at least one path. If abstention and guessing without a path are allowed, a fair guess earns $1/2$ and wins in the last row. For $q>1/2$ a receiver able to invert its prediction can exploit anticorrelation.

## One spare for two receivers

Give two receivers two primary paths each and one common spare. Each wants it only if its two reports disagree. Resolve simultaneous requests by a fair coin. A served receiver uses the spare report to break the tie. An unserved one takes its first report. The spare carries a fresh independent observation of the selected source. The model assumes such routing before the later partner arrives, with unchanged per-path reliability. The two sources need not agree. The price is per installed channel, not per observation or unit waiting time.

At $p=1/4$ the other receiver requests with probability $3/8$, independently of this receiver's errors. Conditional on requesting, service thus has probability $13/16$. With a dedicated third path the gain is $3/32$. The shared gain is $(13/16)(3/32)=39/512$ in error probability. Each pays for $5/2$ paths on average under equal cost sharing.

The pair beats the one-path return per receiver exactly when

$$(1-2q)\frac{39}{512}>\frac{3}{128},\qquad q<9/26.$$

Private expansion ceases to improve the one-path return at $q=1/3$. Thus **for $1/3\le q<9/26$ sharing beats every fixed private path count** in this class. At the lower endpoint the advantage is $1/512$ per receiver. An extra switching or delay cost of that size removes the strict advantage. A variable-price private service or a receiver able to wait for new signals is outside the comparison.

## Checks and scope

~~~sh
python3 -B check_ray_shield.py
file="$PWD/RayShield.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

Eleven Lean lemmas check mixer and threshold algebra, the decision inequality, central-count algebra, scalar gain and price comparisons, and the pooling threshold and surplus. Python enumerates sign words through 13 paths, both arbitration outcomes for every five-error pattern and source pair, and exact rational error and price comparisons. The likelihood argument, independence assumptions, physical interpretation and general binomial derivation are written.

This is conditional selection among signalling architectures. It assumes an existing pattern and permits selection for costly protection later. It does not establish molecular inheritance, a historical sequence for abiogenesis or a mechanism for acquiring the spare.
