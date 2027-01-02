# Can a phase-sensitive receiver cross the shell replacement barrier?

[Lean](ShellEntrain.lean) · [Checks](check_shell_entrain.py) · [Independent inheritance](SHELL_CONTEST.md)

**Yes in a receiver model that lets a silent slot listen again.** With a fixed single opportunity, destructive interference alone gives exactly the old intact-copy probability. With two retries and a specified handoff budget, a closed five-shell team grows at 1.079974 intact daughters per parent. Its rate beats the bounds for all other sizes. The feedback sign and access to extra signals are decisive.

## Keep resources fixed

Use the earlier shell game at reset price $c=10/3$. With $k$ members, joint error entropy $H$ and fresh harvest $F\le k(k+1)$, the group has $[F-cH]_+$ site yields available. The members supply gross power shares $p_i$ summing to one. A daughter needs one copy of every member in $k$ accepted slots. Missing a type ends that lineage. The five-shell benchmark uses all four-element subsets of five vertices, has $H=4$ and attains $F=30$ with equal shares. Its independent growth was $16/25$. The previous $80/123$ was a ceiling over prices for competitive closed teams with independent draws.

## Replace the inheritance channel

The parent transmits a common periodic waveform with distinguishable orthogonal harmonics. Member $j$ has complex coefficient $z_j$ with $|z_j|^2=p_j$. A slot couples to one mode proportionally to its received power. Assume a mode carries its member's identity and can install it. After a capture the receiver keeps just that mode for the next slot. All older selections are forgotten. There is no census of missing types or score for closure.

In a frame rotating with the selected harmonic, let the resonator relax from zero toward $z$ by $x\mapsto x+(z-x)/2$. After one update it holds $z/2$. Subtract this locked response coherently from the incoming waveform. The last mode now has one quarter of its original power. Other modes are unchanged by orthogonality. Adding the same response instead gives $9/4$ of the previous power. This factor is simply a squared amplitude ratio.

Write $q$ for the residual fraction. For destructive feedback, an opportunity after $i$ yields member $j\ne i$ with probability $p_j$, repeats $i$ with probability $q p_i$, and is silent with probability $(1-q)p_i$. This is an assumed linear power-to-capture law. On silence retain the same receiver state. For unlimited listening, normalizing by $D_i=1-(1-q)p_i$ gives the next accepted distribution. The constructive control uses normalized power directly.

For equal powers every accepted slot is still uniform. For five members the immediate repeat probability falls from $1/5$ to $1/17$. Thus the joint distribution of histories changes while the one-slot marginals agree. With limited retries silence can prevent completion. Conditional on completion the equal-power symmetry remains.

## Comparing unequal competitors

Set $n=k-1$. Every intact sequence is a permutation. Its numerator is $\prod_i p_i$ and its denominator contains every $D_i$ except the one for the final mode. Grouping the $n!$ permutations per final mode gives

$$P_{\rm intact}=n!\left(\sum_i D_i\right)\frac{\prod_i p_i}{\prod_i D_i}
\le \frac{n!}{(n+q)^n}.$$

The vector $D/(n+q)$ is a doubly stochastic mixture of the power shares. Weighted AM–GM gives the bound with equality at uniform power. A zero share cannot be inherited. No comparison presumes that unequal rivals are less efficient without proof.

| Five-shell channel | Intact daughters per parent before handoff cost |
|---|---:|
| Constructive feedback, normalized | 0.262144 |
| Independent | 0.640000 |
| Subtractive feedback, one opportunity | 0.640000 |
| Subtractive feedback, wait for capture | 1.226039 |

## Waiting and work

A daughter attempt costs one yield plus $w$ per handoff, including failed attempts. This is a budget for the whole handoff including any retries. We do not derive the cost of a laboratory receiver. For unlimited listening the five-shell benchmark wins and grows for $0\le w<18879/334084$.

With equal powers the silent probability is $d=3/(4k)$. With at most $r$ retries per handoff, the independent intact probability is multiplied by $(1+d+\cdots+d^r)^n$. This follows by summing the disjoint possibilities for how many silences precede a required distinct capture. When $r=0$ the gain is exactly one. For a zero-cost unlimited receiver the expected number of opportunities per five-slot attempt is $1+4(20/17)=97/17$. Even a failed attempt is budgeted for all slots.

| Handoff work | Retries allowed | Five-shell growth |
|---|---:|---:|
| 0.02 | 1 | 1.036448 |
| 0.03 | 1 | 0.999432 |
| 0.03 | 2 | 1.079974 |

The last row beats every other size even allowing those rivals unlimited retries at the same handoff fee. A five-shell team using five or more bits also falls below replacement. Four bits force the full five-vertex arrangement by the earlier support bound. This identifies the winning geometry among eligible teams. As before, interpreting the shell memberships as a three-sphere requires filling the cells.

If opportunity throughput is the bottleneck, the conclusion can change. With unlimited retries and $w=1/20$, intact growth is above one per parent, yet multiplying by $5/(97/17)$ gives less than one per five opportunities. These are different resource comparisons. No claim is made that waiting is free, that the controller evolves, or that a group with no pre-existing correspondence between modes and operators can copy itself.

## Scope and reproduction

Lean checks 24 declarations. They include the rotating-frame dynamics and power identities, preservation of uniform marginals, product inequality, formula grouped by last mode, all-size comparisons, geometry implication, fixed-opportunity cancellation and finite-retry arithmetic. The stochastic interpretation, counting permutations per final mode, finite waiting law and physical channel assumptions are written arguments. Python checks 264 complex waveform cases, 372 exact power/response cases, five-slot marginals, truncated event trees and 32,767 six-label teams. The last enumeration compares unlimited-listening ceilings. The finite-retry comparison uses the stronger rival bounds.

From the Workshop root with Mathlib built, run

~~~sh
python3 -B checks/cut-readout/check_shell_entrain.py
cd lean/mathlib
src="$PWD/../../checks/cut-readout"
out=$(mktemp -d)
lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH"
  for m in OperatorUpkeep OperatorNoise LoopContest ShellContest; do
    lean -j1 -DwarningAsError=true --root="$2" -o "$1/$m.olean" "$2/$m.lean"
  done
  lean -j1 -DwarningAsError=true "$2/ShellEntrain.lean"
' sh "$out" "$src"
~~~
