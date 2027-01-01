# Can a shared clock survive a change that cannot be copied?

[Energy selection](CLOCK_RAY_SORT.md) · [Learning a connection](CLOCK_RAY_POLAR.md) · [Lean](RayDetour.lean) · [Reproduction](check_ray_detour.py) · [Index](README.md)

Two simple swaps put a group of oscillators into its most productive arrangement. **Every two-swap route goes through a configuration that a short signal cannot pass on with the receiver below.** If each change must produce a working descendant, a temporary change of polarity opens a four-step route. If the two swaps can occur inside one group, the intermediate arrangement need never be transmitted.

Here the difference arises from when the wiring has to work as a message. Every change still takes a resource opportunity. The model does not give free computation or place those changes outside physical time.

## A finite window with no oracle for successful copying

Use the signed assignments of [RaySort](CLOCK_RAY_SORT.md). A list such as $(2,3,-1)$ sends features 2, 3 and 1 to the three rows, reversing the last polarity. A row $i$ carrying signed entry $p_i$ has rate

$$r_i=a_i+\operatorname{sign}(p_i)b_{|p_i|}.$$

Indices start at one. Put $h=1/(k-1)$, $k\ge3$, and let $a_i,b_i$ differ from $3+(i-1)h,1+(i-1)h$ respectively by at most $h/400$, staying inside their original bands. The two grids are supplied. The inherited assignment is free. Each signal lasts $T=9/h$ with fixed total energy per candidate route.

Change two receiver details from [RayPolar](CLOCK_RAY_POLAR.md).

1. Compare phase advances from local contact. Store each candidate's initial phase and subtract it. For a proposed route referring to row $l$ in the source, its power as a fraction of its own input is $\cos^2((r_i-\sigma r_l)t+e(t))$, with $\sigma=1$ for matching polarity and $-1$ for opposite polarity. Assume continuous $|e|\le0.1$ radians after subtraction. This follows for example if each collective offset changes by at most 0.08 over the packet and the comparison errors at the two endpoints are at most 0.01 each. The weighted offset coefficients in RayPolar have absolute sum one. Settled oscillators have constant offsets.
2. Store the energy on each route to the end of the packet. Each store reaching $173/200$ of its incident packet energy operates its latch. A row with competing latches blocks the handoff. This conflict rule replaces immediate inhibition by the first latch. There is no comparison against the true wiring. Packet termination, a contact reference and a mechanism that rejects simultaneous claims are supplied.

The true route always qualifies. Any route with $|r_i-\sigma r_l|T\le0.09$ also qualifies because the phase discrepancy stays within 0.19. Any route with $|r_i-\sigma r_l|T\ge8$ fails by the integrated energy bound of RayPolar. Opposite polarities in the comparison cannot alias since every $r_i\ge1$.

There is no undecided middle case in the stated bands. The nominal positive rates are $4+(i+p_i-2)h$. The nominal negative-polarity rates are $2+(i+p_i)h$. The bands are separated by at least one. Within a band, nominal rates agree or differ by at least $h$. The errors in any pairwise gap total at most $h/100$. Multiplying by $T$ gives at most 0.09 or at least 8.91 respectively.

Consequently a packet is accepted exactly when the following pairs are distinct across rows

$$\boxed{(\operatorname{sign}(p_i),\ i+p_i)}.$$

The rows are compared through the candidate routes, so a duplicate produces an additional qualifying route. The receiver does not evaluate this integer test. The test is a consequence of the power integrals and the chosen latch rule. Exact equality of physical frequencies is unnecessary.

## The isolated winner

A finite mixer supplies useful work $F(p)=\sum_i r_i^2/2$ from total energy $S=\sum_i(a_i^2+b_i^2)$. Only one output pays for occupation. The best wiring $I=(1,2,\ldots,k)$ follows from the [rearrangement argument](RaySort.lean). It passes the receiver test because its sums are $2i$.

Suppose each change exchanges two signed entries. A parent one exchange away from $I$ must itself have entries $j,i$ in positions $i,j$. Both sums equal $i+j$, regardless of parity. **No such parent can transmit.** No sequence of individually transmitted swaps reaches the winner from another assignment. This is an obstruction to discovery even with indefinitely many trials.

Now allow a single entry to reverse polarity. Every admissible last change into $I$ must be a reversal. Its parent has the identity assignment with exactly one negative sign, costing $2a_i b_i\ge6$ in useful work relative to the winner. Such a parent has positive work and passes the test. Start with $C=(2,3,1,4,\ldots,k)$, whose first three sums are $3,5,4$. Its loss relative to $I$ is smaller than six. Indeed, the loss on the first three rows is at most three by subtracting their common input baselines and bounding each remaining product by one. A process accepting only increases in work still cannot reach $I$.

With ordinary mutation one shortest route on the first three rows is

$$ (2,3,1)\to(2,3,-1)\to(2,-1,3)\to(-1,2,3)\to(1,2,3).$$

All five states pass. At least two exchanges are necessary to undo a three-cycle and the number of sign flips must be positive and even. Four changes therefore suffice and are necessary. The same path works inside any consecutive triple. Disjoint consecutive triples have disjoint ranges for their positive sums. With one triple repaired at a time there is at most one negative sign. This gives a route for arbitrarily many such defects. It does not prove connectivity from every viable founder for all $k$.

For the graph of all viable signed wirings at small sizes, [breadth-first search](check_ray_detour.py) from $I$ gives the following counts. Edges are reversible exchanges or single flips with viable endpoints.

| Rows | All signed wirings | Viable all-positive | Viable signed | Reachable signed | Farthest distance |
|---:|---:|---:|---:|---:|---:|
| 3 | 48 | 3 | 32 | 32 | 6 |
| 4 | 384 | 7 | 216 | 216 | 7 |
| 5 | 3,840 | 23 | 1,744 | 1,744 | 9 |
| 6 | 46,080 | 83 | 17,376 | 17,376 | 11 |
| 7 | 645,120 | 405 | 203,264 | 203,264 | 13 |

The assignment calculation works for arbitrary sizes. The earlier Walsh oscillator construction directly supplies powers of two. In the divisible population model, give blocked parents zero reproductive weight. Any positive-mass viable path with nonzero mutation probability can seed the winner. The earlier retention bound still holds once it appears, since blocking competitors can only lower their productive weights. It requires mutation below the relative work margin. A finite lineage can die out.

## Holding the number of changes and energy tests fixed

For a concrete control take $a_i=3+(i-1)h$ and $b_i=1+(1-h/400)(i-1)h$. This small tilt breaks exact ties. In units of $1/[400(k-1)^2]$ each within-band difference is $400(k-1)$ times a nominal integer gap plus a signed correction from the two column indices. The correction is nonzero for a nominal tie and has magnitude at most $k-1$. Thus a longer packet of duration $8\cdot400(k-1)^2$ resolves all assignments. The short packet still has the obstruction.

Give one lineage four opportunities, starting at $C$. At each opportunity the current wiring must pay a fresh independent barrier uniform on $[0,S]$. Its chance of paying is $w(p)=F(p)/S$. Failure ends the trial. After payment, independently leave the wiring unchanged with probability $1-\mu$ or choose one of $L=k+\binom{k}{2}$ elementary moves uniformly with probability $\mu$. Write $q=\mu/L$. An internal move is a reversible relabelling given the chosen move. The stochastic choice and payment need not be reversible.

**Transmit after every change.** Require the starting state and each subsequent state to pass the short receiver test. There are four length-four paths to $I$. Both exchanges must lie on the three moved entries because their product is a three-cycle. The two flips reverse the same feature and then restore it. The negative feature must break the tie of the final transposition, so it too belongs to the triple. Enumerating on these three entries therefore suffices at every $k$. The exact probability of reaching $I$ by opportunity four is

$$P_1=q^4 w(C)\sum_{(C,p_1,p_2,p_3,I)} w(p_1)w(p_2)w(p_3).$$

**Transmit after each pair of changes.** Test the starting state and the states after opportunities two and four. Keep all four barriers, including the barrier paid by the intermediate wiring. There are three decompositions of the three-cycle into two swaps. Let $M$ be their three intermediate transpositions. Counting only trials doing those swaps first and then remaining unchanged twice gives

$$P_2\ge q^2 w(C)\left(\sum_{p\in M}w(p)\right)[(1-\mu)w(I)]^2.$$

The counted trials end at the winner after all four payments. In both protocols the random changes are drawn without looking ahead. For fixed $k$, the lower bound on the ratio grows as $\mu^{-2}$ for small mutation. The second protocol supplies internal storage and uses fewer full transmissions. The comparison equalises opportunities and mixer barriers, leaving the cost of memory, timing and the different number of packets open.

| Rows, $\mu=0.01$ | Every change, exact probability rounded | Every pair, contribution rounded | Guaranteed ratio above |
|---:|---:|---:|---:|
| 4 | $1.24959\times10^{-12}$ | $1.62519\times10^{-6}$ | 1,300,000 |
| 16 | $5.90129\times10^{-17}$ | $8.85068\times10^{-9}$ | 149,000,000 |

Even the larger contribution at 16 rows is tiny. A large relative gain gives no guarantee of likely discovery. These are four-opportunity probabilities from a specified founder, not eventual takeover probabilities. The fourth-power obstruction disappears if a three-cycle is an elementary mutation or a longer signal separates the intermediate states. With immediate first-route inhibition the present proof no longer applies and correct copying would need a separate check.

## Scope and reproduction

[Lean](RayDetour.lean) imports [RayPolar](RayPolar.lean) for the continuous credit bounds. It checks the near and far implications, perturbation margins, the final-swap obstruction for every finite size, the signed triple path, scalar length and work bounds, and probability algebra. The reduction of the circuit to the integer test, path count and population interpretation are written arguments. [Python](check_ray_detour.py) checks the gap inequalities from integer rates for every signed wiring at sizes two through seven, searches the viable graphs, and uses rational arithmetic for the four-step probabilities. An independent forward recurrence checks the strict probability at four rows.

Run in this directory with Python 3.10+ and Workshop's Lean 4.36.0 environment. The temporary directory holds only the local import.

~~~sh
python3 -B check_ray_detour.py
src="$PWD"
out="$(mktemp -d)"
(
  cd ../../lean/mathlib
  lake env lean -j1 -DwarningAsError=true --root="$src" -o "$out/RayPolar.olean" "$src/RayPolar.lean" &&
  env LEAN_PATH="$out" lake env lean -j1 -DwarningAsError=true "$src/RayDetour.lean"
)
~~~
