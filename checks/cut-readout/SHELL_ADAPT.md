# Can subtractive feedback and flexible timing evolve together?

[Lean](ShellAdapt.lean) · [Reproduction](check_shell_adapt.py) · [Receiver model](SHELL_ENTRAIN.md) · [Shell game](SHELL_CONTEST.md)

A lineage starts with no feedback and a rigid schedule. Waiting after silence initially does nothing because every slot produces a signal. Once waiting is available, subtracting the last captured mode can make a duplicate silent and give another mode a chance. A rule admitting only immediate improvements cannot take the first step.

## What competes

Use the shell game with equal incoming power, distinct modes and maximal harvest. Members compete for slots. Teams compete through the number of intact daughters per unit effort. Each daughter needs all $k$ distinct types in $k$ accepted slots. We seed each team design separately and hold it fixed. We supply a receiver with memory of the previous mode, access to signed coherent feedback and the ability to retry. Only the settings evolve. The receiver traits pass together to an intact daughter subject to mutation. There is no separate reward for the sign, timing, geometry or primality.

At reset price $c$ and joint error entropy $H$, the available yield is $[k(k+1)-cH]_+$. As in the shell game, identifying a vertex across disconnected components preserves $H$, so at most $\binom{H+1}{4}$ distinct shells fit. The grid uses the smallest feasible $H$ for each size. Five distinct shells at $H=4$ require all four-subsets of five vertices.

## From slot probabilities to growth

Draw the first mode uniformly. On each subsequent handoff combine the preceding mode with signed relative amplitude $g$. Put

$$q=(1+g)^2,\quad S=1+(q-1)_+/k,\quad z=w(1-q)_+/k.$$

Each different mode has probability $1/(kS)$ and the previous mode has probability $q/(kS)$. On silence retry with probability $w$ and otherwise fail the copy. Thus $z$ is the unconditional retry probability. Summing the geometric series gives $1/[kS(1-z)]$ for each required different mode. There are $(k-1)!$ successful orders after the first draw.

Charge all nominal slots and handoffs even on failed copies, with independent retry opportunities, a symmetric feedback charge and pooled mean effort. The expected extra draws per handoff are $z/(1-z)$ for $k\ge2$. A singleton has no handoff. The model growth rate is

$$G=\frac{[k(k+1)-cH]_+\, k!/k^k}
{[S(1-z)]^{k-1}\left(1+g^2/20+\frac{k-1}{k}\frac z{1-z}\right)}.$$

For a singleton omit the waiting term. The charge coefficient and free dormant waiting are assumptions. This is a generation model with an effort charge, without a hard deadline or a derivation of physical heat.

## A neutral path and a blocked path

For $k=5,H=4,c=10/3$, the founder and the waiting-only mutant both score $16/25$. Any nonnegative gain or rigid schedule scores at most that much. Full cancellation with continued listening scores $5/4$ after costs. Partial settings also improve on the founder (Lean theorem `intermediate`). A constitutive cost for unused waiting would remove the neutral step.

With probability 0.99 each birth copies both settings. Otherwise choose uniformly among the four signed single-coordinate steps, holding at boundaries. Use $-1\le g\le1$, $0\le w\le1$. On the unit mesh the path $(0,0)\to(0,1)\to(-1,1)$ contributes at least $(0.64/400)^2=1/390625$ expected mass at generation two. Retention gives at least $(99/80)^n/390625$ at generation $n+2$. Every other size and every five-shell team with $H\ge5$ has rate at most $32/27$. From generation 502 the lower bound exceeds 100 times the rival upper bound per equal initial unit of mass.

Within the efficient five-shell lineage let $T$ be total expected mass and $B$ the part missing either trait. Then $B_{t+1}\le(16/25)B_t+T_{t+1}/100$, since every other entry into that class requires mutation. Summing shows **over 97% of cumulative expected births** through any generation $N\ge102$ have both traits on the unit mesh. Lean checks the scalar bounds and these implications given the flux inequalities. The sampling law, shell interpretation and derivation of the fluxes are written arguments.

## Can a finite population reach it?

Assume independent Poisson daughter counts with means $G_i$ and mutation matrix $M$. Survival for another generation obeys $s_i(t+1)=1-\exp(-G_i\sum_j M_{ij}s_j(t))$ starting at $s_i(0)=1$. The script computes this recursion and expected mass separately in floating point. Recovery means expected mass first exceeds the initial unit.

| Mutation step | Recovery generation | One founder survives to generation 600 |
|---|---:|---:|
| 1 | 52 | 0.00001318 |
| 1/2 | 93 | 0.00000005732 |
| 1/5 | 208 | $9.05\times10^{-16}$ |
| 1/10 | 394 | $3.00\times10^{-28}$ |

Even the first row needs about 52,601 independent founders for a 50% chance of at least one surviving lineage. The expectation can be dominated by exceptionally rare successes. With strict improvement required the founder never changes.

The exact rational grid checks 13,860 combinations of sizes 1–20, gains and waiting probabilities spaced by tenths and three prices. At prices 10/3 and 4 the best size is five. At price 2 **four wins** with score 80/39. The earlier price selects a prime size in this comparison. It supplies no general law favouring primes, spatial dimensions or holographic geometry.

From the Workshop root with Mathlib built, run

~~~sh
python3 -B checks/cut-readout/check_shell_adapt.py
cd lean/mathlib
src="$PWD/../../checks/cut-readout"
out=$(mktemp -d)
lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH"
  for m in OperatorUpkeep OperatorNoise LoopContest ShellContest ShellEntrain; do
    lean -j1 -DwarningAsError=true --root="$2" -o "$1/$m.olean" "$2/$m.lean"
  done
  lean -j1 -DwarningAsError=true "$2/ShellAdapt.lean"
' sh "$out" "$src"
~~~
