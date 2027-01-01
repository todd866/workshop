# When can a shared clock use its pulse record as memory?

[Lean proofs](KitSpoke.lean) · [Exact checks](kit_spoke.py) · [Work and selection model](KIT_WHEEL.md) · [Powered carrier](KIT_CROWD.md)

Two devices begin with opposite internal settings. Give them the same six kicks. Both deliver a single payment, a double and a single. Both finish in the same state. If the record also says **which encounters passed without a payment**, we can distinguish their histories.

| Incoming direction | 0 | 1 | 1 | 0 | 0 | 1 |
|---|---|---|---|---|---|---|
| Initially expects 0 | · | · | single | · | double | single |
| Initially expects 1 | single | · | double | single | · | · |

This example allows a change of direction. In a fixed ideal direction the input cannot contain both 00 and 11. Even then a total count can fail. On 00001 the four-stage devices at stage 1 give · double · double single and single single single · ·, both ending uncommitted.

The first example comes from a family with a stronger property. For **any finite sign sequence**, the final device state, incoming signs, one release/no-release mark per encounter and two boundary flags recover the initial device state and hence its whole history. Each site uses its own sequence. No timestamps or ordering across sites are needed.

With access only to the current step there is an obstruction for every finite deterministic reader of the type below. Even if it can distinguish all four mechanical actions, it cannot be reversible on its own and optimally adapt to both directions from every start. In the family here the ambiguity costs exactly one binary choice when it occurs. With the local record, the same choice is already determined.

## The problem each device solves

Use the [two-kick reader](KIT_WHEEL.md#a-resource-constraint-independent-of-timing) on one edge. Its input is a sequence of signs. On an empty rotor a kick may be released immediately as a single or stored. A stored kick plus the next one must yield a double for equal directions or cancel for opposite directions. The rotor returns to empty in either case. The four mechanical actions are store, single, double and cancel. Only single and double pay.

In one long spell call the favoured direction $F$ and the other $B$. The large-ring law is $F\to F,B$ with equal probabilities and $B\to F$ with certainty. Devices see the signs, never which sign is favoured. With single value $a>0$ and double value $b>4a$, the [work comparison](KIT_WHEEL.md#what-a-crossing-predicts) shows that an optimal recurrent class must hold $F$ and release $B$ whenever empty on the supported inputs. This optimum is for gross work before the new costs below. We use it to constrain the machines, then compare net returns with those costs included.

## Why a machine with no other output gets stuck

Allow arbitrarily many finite labels, also while holding a kick. Require that the old state be recoverable from the incoming sign, mechanical action and new state. This is a statement about a single step. A bath, additional output, retained history, random seed or external direction indicator could change the problem.

Take a closed recurrent class of (state, next input) under one direction. Let $E$ consist of the empty labels occurring there. It is nonempty since a held state empties on the next step. Every successor can receive $F$, so every label in $E$ can receive $F$ and then must store it. Both $FF$ and $FB$ are possible and return to $E$.

The map taking an empty label through $FF$ is injective if each step can be undone. The two actions are always store and double. An injective map of a finite set into itself is onto. Thus every label in $E$ occurs after $FF$, when either sign is possible. Every one of them must therefore cash $B$ and stay in $E$ on that input too.

The words $FF,FB,B$ now exhaust the machine's possible moves from empty, for **any** sign sequence. They never leave $E$. On reversal it keeps cashing the newly favoured sign and storing the other one. An optimal reversed recurrent class cannot exist inside this trap. This contradicts optimality in both directions from all starts. The proof also forces a collision **within** the original recurrent class. Lean's theorem *trapped* checks the finite surjectivity step and its closure consequences. The recurrent-class interpretation is mathematical reasoning outside Lean.

## A device which changes its mind

Choose $L\ge1$. Use indices $j$ modulo $L$, writing $j^+=j+1\bmod L$. There are $4L+3$ states.

| State | Kick $s$ | New state | Action |
|---|---|---|---|
| Uncommitted $O$ | either | $H_{s,*}$ | store |
| Ready $E_{g,j}$ | $s=g$ | $H_{g,j}$ | store |
| Ready $E_{g,j}$ | $s\ne g$ | $O$ if $j^+=0$, otherwise $E_{g,j^+}$ | single |
| Held $H_{g,j}$ | $s\ne g$ | $E_{g,j}$ | cancel |
| Held $H_{g,*}$ | $s\ne g$ | $O$ | cancel |
| Held $H_{g,i}$ | $s=g$ | $E_{g,j^+}$ with $j=i$ or $0$ for $*$ | double |

The stage advances once per payment. $O$ and its held version both have stage zero. The index counts only local releases, so it never needs an external reset signal. The extra states relative to the [five-state optimum](KIT_WHEEL.md#how-much-memory-buys-the-optimum) keep the source of a stored kick distinguishable until the double that can pay for its own extra record.

Under the ideal law a wrong ready label can only encounter singles and cancellations until it reaches $O$. It reaches $O$ after at most $L$ such singles. Each arrives almost surely since a run of favoured inputs has a uniformly positive conditional probability. From $O$ the first equal pair tested has to be $FF$ and sets the correct label. A correct label reaching $O$ on a single has just seen $B$ and must next see $F$. A cancellation there again ends in $B$. Thus it keeps making optimal decisions. An arbitrary initially held kick only requires handling the first step separately.

## Where the missing bit goes

Fix the current sign, action and new state. There is exactly one type of collision. A double of sign $s$ entering $E_{s,1\bmod L}$ could have come from $H_{s,0}$ or $H_{s,*}$. One extra tag saying which it was suffices, and at this output two alternatives are necessary. The other steps are individually invertible without a tag. The output indicates when to read it. No separate presence marker is needed.

Alternatively retain the kind of the most recent payment. Write $P=1$ for a single and $0$ for a double. Update $P$ only on payment. A direct invariant of the table is

$$
\text{uncommitted origin}\quad\Longleftrightarrow\quad
P=1\ \text{and stage}=0 .
$$

Uncommitted origin means $O$ or $H_{s,*}$. Choose the initial boundary flag consistently. At an ambiguous double the **previous** $P$ supplies the missing bit, including after arbitrarily many silent pairs. This works for arbitrary signs, even during changes of direction.

We can reconstruct that previous flag from a simpler record. Start with the initial occupied/empty flag. An empty rotor and silence mean store. An occupied rotor and silence mean cancel. A payment means single or double according to whether the rotor was empty or occupied. Updating occupancy therefore recovers all four actions from one payment bit per input. Starting with the other boundary flag, a forward scan labels each step with its previous $P$. A backward scan from the final state then recovers every predecessor. The Lean theorem *binary_rewind* proves this for lists of any length and even for an arbitrary permutation of the stages. The rate analysis uses a single cycle.

This uses a local record indexed by **all encounters**, including silence, and the signs still have to be available. A payment count or list of amounts does not provide that record. Reusing an existing record can save an extra tag. Creating or maintaining the whole record solely for this purpose could be much more expensive.

## A fair bit locally, determined by the preceding record

Once adapted, after a single the next release is a double. After a double the next release is equally likely to be a single or double. Indeed a backward input immediately gives a single, while a forward input can only begin a double or a cancelled pair followed by another forward input. Thus the fractions of singles and doubles among releases are $1/3,2/3$. The release chain is irreducible and aperiodic, so sampling every $L$ releases gives these same fractions at each stage.

Here are unnormalised stationary weights just before a kick. Rows inside a range occur once per listed index.

| Device state | Incoming $F$ | Incoming $B$ |
|---|---:|---:|
| $E_{F,0}$ | 2 | 1 |
| $O$ | 2 | 0 |
| $H_{F,0}$ | 1 | 1 |
| $H_{F,*}$ | 1 | 1 |
| $E_{F,j}$ for $1\le j<L$ | 4 | 1 |
| $H_{F,j}$ for $1\le j<L$ | 2 | 2 |

All other weights vanish. Each stage has mass nine. To check the table, the two units of double flow from each stage give one unit of each sign at the next ready state. One single adds one forward unit there, going to $O$ instead at stage zero. Cancellations return the other forward units. A store divides its weight equally between the two possible next inputs. This also covers $L=1$. All these states communicate by repeated doubles, a single at the last stage, and cancellations. The preceding adaptation argument rules out a second closed class.

For every $9L$ kicks in stationary proportions there are $L$ singles, $2L$ doubles, $2L$ cancellations and $4L$ stores. Only two doubles require tags, one from each possible predecessor. Even knowing the favoured sign, the two predecessors are equiprobable conditional on that particular output, input and action. Their conditional entropy at that event is exactly one bit. With the previous record it is zero. This does not say that successive tags are independent or that their erasure must dissipate a particular amount of heat.

In the [noisy ring limit](KIT_WHEEL.md#why-the-counts-apply-during-noisy-competition), the same rates hold for each **fixed** $L$. For the finite Markov chain of reader state and sign, any reward centred at its stationary mean has a bounded potential solving $(I-P)V=r$. Indeed the nullspace consists of constants by the maximum principle on the unique closed class and eventual entry into it. The range therefore has codimension one and equals the stationary-mean-zero subspace. Telescope separately on each unanimous spell as in the linked argument. Boundary terms, the finite-ring change of transition probabilities, centred transition noise and mixed spells all contribute vanishing aggregate relative error. In particular the common count for a typical edge is retained. This does not control devices whose size diverges with the ring.

## Switching takes longer as tags become rarer

Start with the wrong ready label at stage zero. Specify the input boundary by taking the last sign to be $F$ in the **new** law. Measure the number of new local kicks until the device first recognises the new direction through an equal pair. No claim is made about averaging over an unspecified distribution of reversal states.

Each wrong-stage single takes mean $e=\tfrac12+\tfrac12(2+e)=3$ kicks. Either the next $F$ suffices or $BF$ cancels and restores the starting condition. Each single ends in $F$. From $O$ the mean waits $u,v$ after $F,B$ solve

$$
u=2+u/2+v/4,\qquad v=2+v/2.
$$

The mean waits are finite by the positive probability of a run of forward signs, and give $u=6,v=4$. Hence at the specified start

$$
\mathbb E[\text{kicks to recognise}]=3L+6,\qquad
\text{extra tags per release}=\frac{2}{3L}.
$$

The product of excess delay above six and tag frequency is exactly two in this family. This is a construction, not a universal lower bound.

## Can the releases pay for the extra storage?

Charge each double $\alpha$ per installed state for maintenance and $\chi$ if it needs a fresh tag. Singles pay neither. This is a service contract per double, not a microscopic law. The average charge per double is

$$
C_L=\alpha(4L+3)+\chi/L .
$$

Require $\alpha(4L+3)+\chi\le d$ for each tagged double to finance itself without borrowing. A reader can change its size by one stage profitably exactly when $4\alpha L(L+1)<\chi$ for the increase, provided the new size is affordable. For $\alpha=1/64,\chi=1$,

$$
16L(C_L-35/64)=(L-4)^2.
$$

This selects four stages, or 19 states, within the family. Even the most expensive release pays its own bill since $19/64+1<16/5$. If the local trace already exists and can be reused at zero marginal tag cost, $\chi=0$ selects one stage, or seven states. This accounts for the variable charge only. It does not make memory, record acquisition or a reversible physical implementation free.

Use the [founder competition](KIT_WHEEL.md#why-an-individual-can-give-up-private-work-and-spread) with private singles and pooled doubles. The devices do not affect the carrier. For $f$ independently sampled founders the comparison score is

$$
W_L=\frac a3+\frac{2(d-C_L)}{3f}.
$$

For the resident, allow any one-empty-label rule that independently holds with fixed probabilities on the two signs and charge it **no** service fees. With equal weighting of the two long directions the best such score is $\max(3a,d/(2f))$. For $d/f>4a$ this follows by scaling the [random-reader comparison](KIT_WHEEL.md#how-much-memory-buys-the-optimum) by $(d/f-a)/3$ and using overhead $(d/f-4a)/(d/f-a)$. Otherwise immediate release is optimal even with the direction supplied. Thus the adaptive device strictly beats the entire comparator class if and only if

$$
C_L<\min\{d-4af,\ d/4+af/2\}.
$$

For the paid four-stage device, $a=1/5,d=16/5$, the exact comparisons are

| Founders | Best uncharged static score | Paid adaptive score | Adaptive increases |
|---:|---:|---:|---|
| 2 | 4/5 | 913/960 | yes |
| 3 | 3/5 | 21/32 | yes |
| 4 | 3/5 | 977/1920 | no against the best |

Against immediate release in a three-founder group, private income falls from $3/5$ to $1/15$ while the adjusted return rises. The between-group advantage pays the difference under the stated inheritance and pooling assumptions. Four founders dilute that advantage enough to reverse selection. At two founders the one-stage device with paid tags loses even to always holding charged the same service tariff for its three states. The four-stage reader beats even the uncharged version. These are strict comparisons in the large ensemble and limiting input law. They establish invasion when the type is available. They do not derive its mutational origin, rule out other reader designs or explain the source of ordered inputs and fresh supplies.

## Checks and scope

* [KitSpoke.lean](KitSpoke.lean) formalises the finite trapping implication, the device and inverse, the boundary invariant, reconstruction from signs and binary marks for all finite lists, the six-kick example, and the wait and price algebra. It takes the balance equations as inputs. The stochastic recurrence argument and thermodynamic interpretation are outside Lean.
* [kit_spoke.py](kit_spoke.py) checks every local input and memory transition at 68 sizes through 512, both directions from every state, exact invariant mass, the waiting equations, both short examples and 176 founder comparisons. It uses the Python standard library and exact arithmetic.
* Run with Python 3.10+ and Lean 4.36.0 in a Lake environment using Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
python3 -B kit_spoke.py
lake env lean -j1 -DwarningAsError=true KitSpoke.lean
```
