# Can an individually costly timing rule spread by helping a loop reproduce?

[Work and turn order](KIT_LOAD.md) · [Lean comparison](KitInherit.lean) · [Exact replay and fixation calculations](kit_inherit.py)

In this finite model, a link can pass on its part of a working relationship by sampling a phase at one of its own payments. A link that does this has fewer chances of passing on its rule than a cheaper neighbour. A lone reader initially loses ground on average. Yet from one reader in $N$ working triangles, its probability of eventually occupying all $3N$ controller slots is **at least 12%**, for every finite $N$ in the contest below. For $N\ge3$ that exceeds neutral copying.

A second test changes only the joint law of three phase shifts. Each shift and every pair of shifts have identical distributions in the two versions. With independent shifts, a reader does worse than neutral. If the shifts add to zero modulo three, takeover has probability **at least 8%** and beats neutrality for $N\ge5$. These are eventual probabilities with repeated opportunities. Most individual founders can still fail.

## The parent sends three marks at different moments

Use a working three-site ring from [the previous model](KIT_LOAD.md). All edges are funded YY and have load $(3,1)$. Name the two ends of each edge left and right consistently around the ring. At a cut where the three phases coincide at $p$, the three left charges $x_i$ are a permutation of $0,1,2$. In a triangle an endpoint that has advanced cannot advance again until both neighbours have caught up. Successive complete layers therefore occur in the actual execution. With all accounts funded, at most one vertex can move because every pair shares an edge with a unique next mover.

At layer $t$ the high receipt on edge $i$ sees equal pre-move phases $p+t$ and left charge $x_i-t$ modulo three. The right end leads precisely when that charge is zero. During three layers each link therefore sees three highs, one right-led. Consider two heritable rules.

* C pays to use the phase of its right-led high. It sends $p+x_i\bmod 3$.
* U uses one uniformly chosen high among the three, independently on each link. Its phase is uniform.

C needs a local payer signal and a phase reading. It does not read another link or identify a successful group. The three C samples in a working triangle occur in different layers. A common phase shift preserves the relation. A sample of any three consecutive highs on a given link contains its unique right-led high. Assembly uses one mark from each link, with buffering supplied. There is no absolute phase reference common to different triangles.

A new link's left charge will be the delivered mark, with right charge its complement to two. A new triangle can keep working exactly when the three marks differ. Conditional on $i$ readers in the parent, the chances of this event are

| Parent reader count | 0 | 1 | 2 | 3 |
| --- | ---: | ---: | ---: | ---: |
| Unperturbed | 2/9 | 2/9 | 1/3 | 1 |
| Uniform shifts constrained to sum to zero | 2/9 | 2/9 | 2/9 | 2/3 |
| Independent uniform shifts | 2/9 | 2/9 | 2/9 | 2/9 |

For example, two C marks are distinct before the shifts. One U mark has one chance in three of filling the gap. With no C there are six permutations among 27 triples.

For the constrained shifts draw a fresh uniform triple on $\delta_1+\delta_2+\delta_3=0\bmod3$ per offer. Every ordered pair has a unique completion. In both disturbance models the **delivered marks before selection**, conditional even on the parent's unshifted marks, have identical uniform singles and pairs. With at least one U, its fresh uniform choice randomises the sum and the delivered triple is uniform. With three C, the initial sum is zero. Constrained shifts leave nine equiprobable triples, six working. The channel law is supplied independently of the population. It contains a three-way dependence. The experiment asks what that dependence does to selection.

## Work pays for the offer

The following assembly rules are additional premises. All links use the same prices. There is no reward for a permutation, a shared frequency or a successful forecast.

1. At a funded equality the sum-port store is empty after the last low. A high gives 32 units, of which 14 pay service and six refill the store. Each of three highs leaves twelve, **36 per edge**. Its three lows use the original service rules and supply the other port's jobs. After the nine site moves the parent is back at its initial phases and charges. Packets for these moves come from outside.
2. Each prospective daughter draws three independent uniform site phases. Of each edge's 36, set four aside and route 32 through the same two-phasor mixer at the new endpoints. A successful mount needs 24 from the sum port, comprising sixteen for two stored charges at eight units each, six for the link and two for handling. The base store starts at zero at equality. Equal endpoints give 32 and unequal endpoints give eight. Thus all three mounts succeed with probability $3/27=1/9$. No site is reset to a desired phase. Failed offers are retired with their spent work. On success the new phases coincide and the charge split is set by the marks.
3. Each successful mount leaves eight plus the four set aside. Transferring a conditional reading costs two of these twelve units for C. The remaining work funds controller copying rights, ten per C and twelve per U. This is a model of a fee paid on successful transfer. The work is spent once. Three controller slots are sampled independently **with replacement** from this weighted pool, separately from the charge split. The ticket weights can be used in all three draws without spending the energy again. A daughter can inherit the marks of all three positions while several of its controllers descend from one position. The inherited controllers act when that daughter produces its own offers.
4. The new triangle must return 36 units per link as a licence fee from its own motion. Each high's twelve units are released only when the matching low completes the exchange. An unfinished exchange cannot be cashed in. It has at most 27 independent uniform site proposals. Any jam occurs by the third layer, giving at most two highs per edge. A working triangle has one enabled site at each proposal and pays in full after nine accepted moves. After the ninth move its accounts are ready to operate again. Unspent attempts are irrelevant. Conditional on a working charge triple, the probability of paying the fee is

$$B=\Pr\{\operatorname{Binomial}(27,1/3)\ge9\}=
\frac{4361070542779}{7625597484987}.$$

Thus the per-offer admission probability is the table entry times $B/9$. Even the best clean parent succeeds only about 6.35% of the time. The gate tests payment. The common factor cancels when comparing eventual takeover, but remains important for resource use and waiting. Any fee strictly above 24 and at most 36 per link has the same effect. Changing the attempt cap to any finite integer at least nine also preserves the relative odds. No global deadline in seconds is assumed.

## Two levels of selection

Only working adults compete for the $N$ places. Meet a pair, draw a fair direction and let the donor attempt one offer. On admission replace the target, otherwise leave the population unchanged. Self meetings are allowed. Examples use independent uniform donor and target, including self. The bound also allows state-dependent pair weights as specified below. This supplies an order of encounters, with no common reproductive generation.

If a parent has $i$ readers, its daughter has $J\sim\operatorname{Binomial}(3,p_i)$, where

$$p_i=\frac{10i}{36-2i}.$$

For either mixed composition $p_i<i/3$. In particular, one reader expects only $15/17$ reader descendants per admitted daughter of its loop. With just one reader in the entire uniform population, both kinds of parent present have the same admission chance. The expected change in reader count at the next admission is $-2/(17N)$ in all three channels.

For a general uniform encounter write $w_i$ for nine times the table entry, $z_i=i/3$ and take expectations over the current adults. The expected reader fraction of the next admitted daughter minus the current fraction, multiplied by mean weight, is

$$\operatorname{Cov}(w,z)+\mathbb E[w(p-z)].$$

The second term is strictly negative in mixed groups. Under independent disturbances the first term is always zero. The reader fraction then cannot increase in expectation and drops strictly on the first admission. Neutral copying at equal cost and equal output has takeover probability $1/(3N)$ from one reader. Under informative transmission, local resampling can create a group with enough readers for the first term to matter. A positive eventual advantage does not require positive drift at every state.

## A bound for every finite population size

Take any fixed rule assigning nonnegative rational weights to meetings from the current vector of reader counts. Conditional on a selected pair the direction must be fair. In every nonterminal vector some pair with positive weight must be capable of changing the vector. In particular, a fixed connected graph of positive meeting weights works. The theorem does not require exchangeability, a large population limit or a specified frequency of meetings in seconds.

For each adult of composition $i$ assign a positive number $r_i$ according to the row below. These numbers are proof certificates. They are absent from the dynamics.

| Channel | $w_0,w_1,w_2,w_3$ | $r_0,r_1,r_2,r_3$ |
| --- | --- | --- |
| Unperturbed | 2, 2, 3, 9 | $(25,22,16,6)/25$ |
| Sum-preserving shifts | 2, 2, 2, 6 | $(50,46,40,17)/50$ |

For population $s$ put $V(s)=\prod_a r_{s_a}$ and let $A_i=\mathbb E[r_J\mid i]$ under the binomial copying law. An admitted replacement of type $j$ by a daughter of $i$ multiplies the expected value of $V$ by $A_i/r_j$. In either row the sixteen directed pairs satisfy

$$w_i(1-A_i/r_j)+w_j(1-A_j/r_i)\ge 0,$$

strictly except for $(0,0)$ and $(3,3)$. This finite inequality is checked in Lean. It implies strict negative expected change of $V$ in every nonterminal state after the two directions are averaged. One can check this before choosing the meeting weights.

The chain is finite. In a nonterminal closed class a state minimising $V$ could not have strictly negative expected change. Thus all closed classes are terminal and absorption occurs almost surely. The fixation probability $F$ is the rational solution of the first-step equations with values zero and one at the two endpoints. Rationality follows by solving the finite nonsingular transient system. At any interior minimum of $F+V$, harmonicity of $F$ and the negative drift of $V$ would contradict minimality. At both endpoints $F+V\ge1$. Therefore

$$F(s)\ge1-V(s).$$

One reader in one triangle has $V=r_1$, giving $3/25$ clean and $2/25$ with sum-preserving shifts. These beat $1/(3N)$ for $N\ge3$ and $N\ge5$ respectively. The proof is a lower bound. It gives no guarantee of a quick takeover. Under independent shifts the strict within-group cost reverses the comparison. For uniform meetings, absorption in that control follows directly since any surviving controller can be copied to all three positions with positive probability and then to every triangle. With independent shifts and zero fee the total reader count is a martingale, giving the neutral benchmark.

## Exact small populations and controls

The table gives eventual fixation probabilities from one reader under uniform proposals, in parts per million rounded down. Initial loss occurs even in rows that eventually beat neutrality.

| Working triangles | Neutral | Independent shifts | Sum-preserving shifts | Clean |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 166666 | 110957 | 141257 | 163880 |
| 3 | 111111 | 73971 | 118056 | 147746 |
| 4 | 83333 | 55478 | 108264 | 140834 |
| 6 | 55555 | 36985 | 100154 | 134653 |

The exact sign comparisons use fractions. At two triangles the initial reader loses even in a clean channel. At three it beats neutrality both clean and under sum-preserving shifts. Combining these calculations with the bounds above covers every uniform population with at least two triangles.

With four triangles, changing the C fee from four to five units per successful transfer takes clean fixation from 8.895% to 6.367%, across the 8.333% neutral level. If each link must copy its controller to its own position, the number of readers per triangle can never exceed its initial maximum. Then the same starting population cannot reach all C. The freedom to resample controllers locally while passing on a distributed configuration is consequential.

## What is verified?

[KitInherit.lean](KitInherit.lean) imports the actual [KitLoad](KitLoad.lean) charge and orientation definitions. Seventeen theorems cover the local sampling identity, inherited phase, finite counts and modular identities, copying disadvantage, the two drift certificates and the minimum argument for any finite population satisfying the stated harmonic equation. The correspondence between the physical protocol and that equation, absorption and the interpretation of the phase distributions are written arguments. The sharp small-population numbers below the general thresholds are computed separately.

[kit_inherit.py](kit_inherit.py) imports [kit_load.py](kit_load.py) and [kit_reserve.py](kit_reserve.py). It replays all 81 aligned phase and charge starts, checks the completed receipts, counts the proposal histories, and verifies the output laws for 432 combinations of working starts, reader placements and channels. It solves the finite uniform contests by exact fraction-free elimination, checks every first-step equation and verifies neutral fixation at every state. To reproduce, set D to the absolute path of this directory and run from a Lean 4.36 mathlib environment (mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, Python 3.10+).

    python3 -B "$D/kit_inherit.py"
    OUT=$(mktemp -d)
    cp "$D/KitLoad.lean" "$D/KitInherit.lean" "$OUT/"
    lake env sh -c 'cd "$1" && export LEAN_PATH="$1:$LEAN_PATH" && lean -j1 -M6500 -DwarningAsError=true -o KitLoad.olean KitLoad.lean && lean -j1 -M6500 -DwarningAsError=true KitInherit.lean' sh "$OUT"

## Limits

The previous [independent-start calculation](KIT_LOAD.md) gives a positive chance to reach an operating ring. Here we condition on a population of such rings and introduce one C rule. The result concerns spread. No repeated mutation is included. Each adult already has a local count, two service ports and access to prepared work. The carrier orientations, fee, buffered transfer, eligible rules, trial budget, whole-loop replacement and separation of controller inheritance from charge routing are premises. A cheap hardwired address at each position could defeat the comparison. A mechanism that creates the sum-preserving channel or makes competing populations share an epoch is still missing.

The full process consumes fresh packets, exports failed attempts and assumes directed copying. The successful charge rotation is reversible. We have not obtained the energetic asymmetry of the whole from a closed reversible system or identified these particular rules in nature.
