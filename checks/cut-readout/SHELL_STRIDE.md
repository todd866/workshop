# Can persistence of a phase stride change which team wins?

[Lean](ShellStride.lean) · [Exact checks](check_shell_stride.py) · [Preceding receiver model](SHELL_ADAPT.md)

**Five gains share against four once the probability of reusing the previous stride passes a threshold between 18.7% and 18.8%.** Both teams use the same receiver. In a broader contest a composite team can beat every available prime team.

## One change to the receiver

Use the price-two control of ShellAdapt. There are $k\ge2$ distinct modes. Members compete for the next slot. A team reproduces intact only if all its members occupy one slot each. The maximal harvest is $k(k+1)$, with reset charge $2H$ for joint error entropy $H$. Full subtraction and continued listening cost $1+1/20+1/k$ in mean effort, including the base unit. We hold these settings and the silence process fixed.

Arrange the modes cyclically. Fix the first accepted phase at zero by translation. The first stride is uniform among the $m=k-1$ nonzero residues. At each subsequent accepted step, reuse the last stride with probability $p$, otherwise draw afresh from all $m$ choices. A fresh draw can repeat it. Reset between copies. There is no test of primality in either rule.

This assumes a cyclic order, equal access to nonzero strides on redraw, no extra bill for persistence, and a common externally varied $p$. We select among seeded team sizes. The stride law and the origin of the ring remain assumptions.

## Derivation

A successful path with $j$ equal adjacent strides has probability

$$\frac{(1+(m-1)p)^j(1-p)^{m-1-j}}{m^m}.$$

Sum over successful paths to get $P_k$. A collision consumes a slot, so pruning a path at its first collision changes no successes. At $p=0$ the result is $m!/m^m$, exactly the earlier receiver's success probability. Multiplying by the net resource yield gives

$$G_k=\frac{[k(k+1)-2H]_+ P_k}{1+1/20+1/k}.$$

For four and five, $H=4$. The counts by increasing $j$ are $(4,0,2)$ and $(8,12,0,4)$. Thus

$$G_5-G_4=\frac{7293p^3+661p^2+1287p-313}{780}.$$

This increases strictly on the unit interval and changes sign exactly once. With positive masses $x,y$ of five and four, respectively, the next share of five is $xG_5/(xG_5+yG_4)$. Any common positive resource normalization cancels.

## Why primes help and where they lose

At $p=1$ a stride $d$ visits $k/\gcd(k,d)$ phases. Every nonzero stride works at a prime size. Nine succeeds for six out of eight strides, enough to beat seven on net yield. When a lineage can choose stride one consistently, every size covers its ring, so the prime advantage in coverage disappears.

Exact grid, sizes 2 through 10, minimum feasible $H$ as in ShellAdapt, equal initial masses and proportional replacement without mutation. The ranges below list sampled points spaced by 0.001. Shares are rounded.

| Sampled reuse probabilities | Winner | Example probability | Share after 50 generations |
|---|---:|---:|---:|
| 0–0.187 | 4 | 0 | 99.9981% |
| 0.188–0.655 | 5 | 0.5 | >99.9999% |
| 0.656–0.861 | 7 | 0.75 | 99.9993% |
| 0.862–1 | 9 | 1 | 99.9999% |

The size limit matters. With full reuse and maximum sizes 8, 10, 11, 20 and 40 the winners are 7, 9, 11, 19 and 37. There is no finite unrestricted optimum at full reuse under the increasing harvest assumption. Prime sizes have perfect coverage and unbounded yield along the primes.

## Verification scope

Lean enumerates the small stride trees, evaluates their weighted sums, proves the unique crossing and share criterion, proves bijectivity at prime modulus and checks a collision at four. The connection of the path weights to the sampling law and resource assumptions is a written argument. Python independently enumerates permutations of visited sites, checks the old baseline, uses exact rational weights and compares fixed strides by direct walks. No claims about the physical origin of phase memory, spatial dimensionality or universal selection of primes follow.

From the Workshop root with Mathlib built, run

~~~sh
python3 -B checks/cut-readout/check_shell_stride.py
cd lean/mathlib
lake env lean -j1 -DwarningAsError=true ../../checks/cut-readout/ShellStride.lean
~~~
