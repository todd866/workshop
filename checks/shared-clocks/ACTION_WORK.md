# How much work can a whole phase reservoir release?

[Lean](ActionWork.lean) · [Exact checks](check_action_work.py) · [Reservoir](ACTION_BATH.md)

For one two-counter reservoir covering all binary strings, an arbitrary unitary on the detached register has a size-independent work ceiling when the rates stay bounded above and away from zero and gaps stay bounded above. Yet splitting the same sites and total capacity into independently prepared reservoirs can give a total release proportional to population size. The split changes the preparation and requires more counters.

## Ledger for all transformations

For a binary configuration $s$ let $r_i=2s_i-1$, $Q_s=\sum_i q_i r_i$ and $E_s=\sum_i e_i r_i$. Here $q_i$ is a positive integer phase charge, $e_i$ the energy gap, and the physical energy is $(E_s+\sum e_i)/2$. Static observers can express both in common redshifted units as in [the exchange test](ACTION_EXCHANGE.md). Write $S=\sum_i q_i$, $R\ge S$ and $D=2R+2-S$. With $H$ strings, counting reservoir completions gives diagonal probabilities $(D-Q_s)/(HD)$.

For the detached register take a cyclic drive returning to the same Hamiltonian. Define $P_{st}=|U_{ts}|^2$ for any unitary $U$. Each row and column sums to one. The mean energy drop $W$ is work available under ideal control. Its maximum is called [ergotropy](https://arxiv.org/abs/cond-mat/0401574). For **every** positive conversion factor $a$, Lean checks

$$4aD W + H^{-1}\sum_{s,t}P_{st}(E_t-aQ_s)^2
=\sum_i(e_i-aq_i)^2.$$

The proof cancels equal input and output sums under the doubly stochastic channel and uses orthogonality of different binary signs under uniform counting. The conservation identity applies also to channels beyond unitaries with these stochastic properties.

If $(e_i-aq_i)^2\le Cq_i$ uniformly, then $W\le C/(4a)$ since $D\ge S$. In particular proportional gaps give no positive drop. This argument covers all collective drives at once, including transformations mixing many states coherently. It assumes a diagonal input. It does not bound drives that also use the reservoir, ancillas or external information.

## Rounding and finite resources

For positive real charges let $z_s=\sum_i q_i s_i$, take $R\ge\lceil S\rceil$, and let $\mu$ be the uniform mean of $\lceil z_s\rceil-z_s$. Now $D=2R+2-S-2\mu\ge S$. The centred charge in the probability changes by at most two. The checked rounded estimate gives

$$4aD W\le 2\sum_i(e_i-aq_i)^2+8a^2.$$

With a fixed lower rate bound this is still bounded independently of population size after division by $4aD$. Hence paying a fixed positive cost per participating site eventually exhausts the return from a single preparation. If the smallest phase charges tend to zero, including in a sequence approaching a horizon, the uniform hypothesis needs checking again.

## A sharp reversal under subdivision

Take $n$ pairs with charges $(1,2)$, gaps $(2,1)$ and $R=3n$. Swap the two bits in every pair. Then $E_t=Q_s$ so at $a=1$ the remainder vanishes. No unitary can do better. The exact maximum is

$$W_n=\frac{n}{2(3n+2)}.$$

| Pairs | One reservoir | Independent pair reservoirs, separate swaps |
|---:|---:|---:|
| 1 | 1/10 | 1/10 |
| 2 | 1/8 | 1/5 |
| 4 | 1/7 | 2/5 |
| 9 | 9/58 | 9/10 |

The single reservoir tends to $1/6$. The separate swaps achieve $n/10$ with $2n$ counters instead of two. The second column of work values is an achievable return, with no optimality claim for joint drives across the product preparation.

If each independent block costs $c$ to set up and blocks are operated separately, net return per pair in blocks of size $n$ is $1/(6n+4)-c/n$. Larger size $m>n$ wins exactly when

$$c>\frac{6nm}{(6n+4)(6m+4)}.$$

At $c=1/10$ **two pairs per block** beat every other positive integer block size, with no size cutoff. This compares uniform blocks by return per pair, ignoring remainders. The value of the setup price is illustrative. It is not derived from reset thermodynamics.

Lean checks the unitary-to-channel construction, ledger, moments, bounds, rounding algebra and block comparisons. The identification with the diagonal state and the saturating pair permutation are written steps. Python independently checks the permutation against exact passive sorting through nine pairs (262,144 strings) and the bounds on 729 integer and 120 rational cases. No preparation engine, net cyclic work, evolution of boundaries or universal numerical action is derived.

From the Workshop root with Mathlib built

~~~sh
python3 -B checks/shared-clocks/check_action_work.py
d=$(mktemp -d)
cp checks/shared-clocks/Action{Exchange,Bath,Work}.lean "$d/"
cd lean/mathlib
lake env bash -ec 'export LEAN_PATH="$1:$LEAN_PATH"; cd "$1"; for f in ActionExchange ActionBath ActionWork; do lean -j1 -DwarningAsError=true -o "$f.olean" "$f.lean"; done' _ "$d"
~~~
