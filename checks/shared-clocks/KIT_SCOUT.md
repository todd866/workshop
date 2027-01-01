# Can one refused move change which clock survives?

[Lean replay and lemmas](KitScout.lean) · [Integer checks](kit_scout.py) · [Earlier joint release rule](KIT_TREE.md) · [Physical service and workloads](KIT_LOAD.md)

**Exchanging two neighbouring events can reverse the value of retaining a refusal.** In a network of three oscillators, the deciding site sees the same information at every one of its turns. Even the separate histories of its two contacts agree after repeated identical states are suppressed. One bit about the order in which the other two sites moved distinguishes the cases.

This is an example of the value of knowing the order of events before a shared count has formed. It arises in a driven model with randomly offered local moves. The outcome scored below is eventual operation of a spanning tree. The dynamics pay for work and copying. They never pay a bonus for agreement.

## One swap, opposite consequences

Label the sites 0, 1, 2. Slot $i$ joins $i$ to $i+1$ modulo three, with workloads $(q,k)=(2,1),(3,1),(5,2)$ in that order. A site can advance its ternary phase only if none of its contacts vetoes. A waiting gate Y can veto. An eager gate E attempts service despite a shortfall and risks losing the link. A paid contact can use surplus to reproduce in a vacant neighbouring slot. See the [accounts](KIT_TREE.md#contact-and-sale).

Start all sites at phase zero, with all contacts eager. Use price 12 for each sale. On the three successive sales flip the new right gate, copy faithfully, then flip the new right gate. All eleven moves are accepted in each history.

~~~text
A    0 0 0   0 2   1 0 2 1 2 1
B    0 0 0   2 0   1 0 2 1 2 1
~~~

At the end the phases are $(2,0,0)$. All three slots have the same gate types, reserve levels and total private charges in the two histories. There are no pending requests.

| Slot | Gates, left to right | Reserve | Private balances A | Private balances B |
|---|---|---|---|---|
| 0 to 1 | YY | full | 0, 0 | 0, 0 |
| 1 to 2 | EY | depleted | 2, 0 | 2, 0 |
| 2 to 0 | EY | full | 2, 0 | 1, 1 |

At each of its three turns, site 1 sees identical incident states before and after it works. Lean replays both paths with the same six entries in that local record. Python also checks the phases at those turns and each incident slot's sequence of changes separately. A continuous observer who kept the **interleaving** of both histories could distinguish A from B. We exclude that extra record when asking what the site can decide locally.

Offer site 1 a move. Its contact with 0 refuses because 1 is ahead. No oscillator changes phase and no service takes place. Compare retaining this refusal by opening the local enquiry described below with ignoring it just this once. In both continuations use the usual strategy and average over **all** subsequent choices, starting immediately after this decision.

| History | Ignore | Retain | Change in percentage points |
|---|---:|---:|---:|
| A | 64.182639% | 66.937821% | +2.755182 |
| B | 72.906840% | 72.829424% | −0.077416 |

These are conditional probabilities of eventual coordination. Both histories are reachable from the same initial state. The mere existence of the pair gives no estimate of how often it occurs. Across 2,300 distinct views with blank marks, one blocker at the proposed site, no previous cut and no full deadlock, at least 158 allow both signs of the effect. That scan groups by current site and both entire incident slots. The eleven-move example additionally matches the local histories above.

**Value of one bit.** Let $a$ be the positive gain in A and $b$ the magnitude of the loss in B, in probability units. An agent knowing which history occurred can choose the better action in each. Any agent with only the common local record must use the same opening probability $p$ in both. Its two shortfalls are $(1-p)a$ and $pb$. The smallest possible worst shortfall is

$$
\min_{0\le p\le1}\max\{(1-p)a,pb\}=\frac{ab}{a+b}\in(0.000753,0.000754).
$$

It occurs at $p=a/(a+b)$. If history A instead has a specified prior probability $s$ within this pair, opening is preferable on average exactly when $s>b/(a+b)$, a threshold between 2.7330% and 2.7331%. A single bit of interleaving information suffices on this pair. Its acquisition and price are open. These are counterfactual decisions about collective persistence. The protocol below has no oracle and does not learn this decision.

## The version with neighbour interactions

Keep the finite connected simple graph, initial eager gates, arbitrary phases, workload and sale rules of [the spanning tree model](KIT_TREE.md). Replace its simultaneous traversal of an entire wait cycle with the following rule. One operation can inspect the site's incident slots and read or update its immediate neighbours. A return can involve both the predecessor and the proposed destination. No site reads the proposal number or network size.

Each slot has a persistent tag, its reduced denominator $q$. Pairwise coprime denominators greater than one are distinct. Only equality is tested. For the continuous version take $\min(\alpha,1-\alpha)$ as the tag. Independence with 1 over the rationals rules out equality between different slots, even after reversal. Exact access to a real tag is an idealisation. A sufficiently long distinct prefix per slot works on any fixed finite instance, with no uniform precision guarantee. The tags supply distinguishing information. There is no designated leader.

A site can be free, the origin of a trail, an intermediate site, the active tip or the tip of a trail being erased. Store a predecessor port at each noninitial site and the opening slot's tag at the origin and active tip. A slot retains its control connection during vacancies. Initially every site is free.

1. **Work first.** Choose a site uniformly and independently. Always try its ordinary move, ignoring the marks. Success at an active tip cancels that enquiry immediately. A tip already erasing takes one clearing step on its proposal whether or not work succeeds. Other successful moves have no control action.
2. **Start.** On refusal at a free site choose a blocking neighbour uniformly. If free, mark the two sites as origin and tip. Otherwise do nothing.
3. **Continue.** On refusal at an active tip select one blocking neighbour uniformly. Extend to a free neighbour by leaving a predecessor trail. On reaching an origin with the same opening tag, release one of the two distinct trail edges touching the current tip, using a fair bit. These are its incoming edge and the proposed closing edge. Use the parity of a fresh uniform price from 12 through 21, which has no sale to affect on a refusal. Any other occupied target aborts the enquiry. Refusals at origins and intermediate sites change nothing.
4. **Clear.** Cancellation, abort or successful release pops the tip immediately. If its predecessor is the origin, free both. Otherwise the predecessor becomes an erasing tip. Each later clearing step uses the same pop. Transfer to the predecessor in the release operation before retiring an incoming edge. A retired slot will never be needed for cleanup.

No ordinary proposal is withheld to support the search. A single trail takes at most $2n$ of its own advances or clearance actions on $n$ sites. Other sites may work in between. No bound on total elapsed proposals follows. This model supplies the control logic and energy for communication. It does not charge that energy to the private jobs.

### Why a stale enquiry cannot release a bridge

The origins and tips are local roles. Distinct trails occupy disjoint marked sites. To start on the same opening edge a second trail would need both of its endpoints free. Thus matching a tag on a live return identifies the actual origin. A closed path is simple because every extension used a free site. Reachable individual slots cannot veto both directions, so a return has at least three edges.

Every step of a live trail remains an actual veto. All sites except the tip are blocked by the next one. Neither endpoint of a recorded veto can move first except possibly the tip. If the tip moves it cancels. Work elsewhere cannot change a slot between two unmoved endpoints, and another trail cannot release that slot. This induction holds while the trail is growing. It need not hold while clearing. In the triangle enumeration 13,896 state and site combinations admit a tip move spoiling the last arc. Continuing after a move would break the invariant.

At a certified return the alternate path around the loop still exists. Removing either incident edge preserves connectivity of the retained slots, counting vacancies. The certificate has no dependence on a timeout or simultaneous snapshot.

### Why the distinguishing information matters

Suppose a local rule only sees an oriented triple of cells and may rewrite all three. A cell includes its outgoing edge's retirement flag. Assume the visible pattern on a jammed three-ring can be repeated twice as a valid six-ring input. There are no unique names, externally supplied size, correlations between random choices or tests of whether the neighbours are themselves adjacent.

Any finite successful three-ring trace can be replayed twice on the six-ring. Perform each move at a centre and then its opposite before going to the next move. The two triples are disjoint. After each pair of moves the two copies agree again, including across the seam. At the first release this cuts two opposite edges on one ring and disconnects it. Finite independent choices of positive probability give this execution positive probability. Thus exact connectivity and eventual release cannot both hold in this repeated-input class.

This control applies, for example, to initially cold YY rings with clockwise phase differences two and only veto directions visible. It does not assume such initial marks and gates are the only reachable states of an eager population. Exposing distinct work tags prevents that doubling. Lean checks the replay for arbitrary triple rewrites. The six-ring test also reproduces the two cuts with the proposed protocol when the tags are deliberately made equal.

## What happens across a population

For fixed graph and admissible loads the two eventual outcomes of [the earlier proof](KIT_TREE.md#how-an-initially-unknown-network-resolves) survive. Almost surely either no working contacts remain, or the surviving contacts form one spanning tree with Y at both ends of each link. This concerns the working slots. Temporary enquiries can still occur on the final tree.

To see this, use the same bounded rank per slot, from zero through three for unprotected, vacant, YY and retired. Suppress purchases by specifying price 21 on eligible work. While seeking a rank increase, any service failure or certified release already succeeds. Otherwise the earlier physical path is unchanged because every allowed proposal works. In an occupied forest one can still force a failure on the E side of an unprotected link. In a YY forest adjoining a vacancy one can still choose the required faithful purchase. On an occupied circuit the earlier workload obstruction forces a failure or a stopped component in boundedly many chosen work moves.

A stopped component contains a directed cycle of vetoes. Clear outstanding marks by choosing only current active or erasing tips, without launching new searches. A working tip cancels, an extending tip consumes a free site, and a retreat only shortens its own path. Finish one trail at a time. Either rank has risen or all marks clear within $2n^2$ proposals. Without a failure or release and with sales suppressed, the stopped cycle cannot have changed. Follow its successive sites from a fresh origin to force a release. This supplies a bounded path of positive probability from any undecided state. Repeating strict rank increases along such paths gives a uniform positive chance of resolution per sufficiently long block, for this fixed instance. Arbitrary histories can lose rank. The argument uses conditional lower bounds on the favourable blocks.

**Fairness alone can fail.** On the cold directed six-ring with distinct tags, repeat the site word `0 3 1 4 2 5 1 4`. Two trails hit each other's origins, abort and clear. Every site is proposed, but the system returns exactly to its starting state without a release. Independent random proposals exclude perpetual repetition almost surely. They remain a substantive assumption.

**Large populations.** The [guarded seeds](KIT_TREE.md#why-large-bounded-degree-populations-are-different) survive the protocol change. The prescribed successful site moves have priority over all marks. During the construction no required edge is on a wait cycle. Use the same separated centres, degree bound $D$, seed probability $a_D=(30D)^{-13}D^{-4}/8$ and packing count $K$ as there. If one of the two release candidates is a chosen seed, a fair bit can protect it by removing the other candidate. The other edge touches an endpoint of that seed. Separated seeds cannot both be candidates at the same tip. At most $2(D-1)$ such successful defences can be used by one seed because each consumes a different neighbouring slot. Preassign independent protective bits per seed for the proof. Their use reproduces the fair release law. These bits are independent of the local sale choices and prescribed site orders used to create seeds. Thus

$$
 \Pr(\text{one working spanning tree})\ge
 1-\left(1-a_D\,2^{-2(D-1)}\right)^K.
$$

This tends to one on growing connected graphs of fixed bounded degree and gives a poor finite-size estimate. It gives no speed of invasion. On the winning tree the same paid motion gives adjacent count differences at most two from takeover, and the same [private workload rotations](KIT_TREE.md#how-much-private-motion-survives) give the full product orbit for pairwise coprime periods or a dense $(n-1)$-torus for rationally independent continuous splits. The timing of leadership still depends on the private balances. No selection of those workloads is claimed.

## What the trail remembers

On the triangle a complete jam is a directed cycle. If no marks exist when the jam begins, each origin is equally likely to start. The next two trail steps are then forced, up to idle proposals. The tip chooses one of the two edges other than the opening edge with equal probability. Averaging over three origins gives the original uniform release rule. Erasing all marks on entry to a jam would recover the earlier triangle probabilities exactly. This is a mathematical control. Implementing that erasure would require recognising the jam.

An actual trail can already have started. In at least 355 of 553 reachable physical jams, different direct entrance marks produce provably different eventual survival probabilities at the same physical state. A separate matched example isolates just one refusal.

* Start with phases $(0,1,0)$ and eager gates. Use `0 1 2 2 1 2 2 1 2 1`. At steps 4, 5 and 10 buy at price 12 and set the respective new gate pairs to YE, YY and EY. The [replay](kit_scout.py) checks that each is a supported copy. All marks are blank.
* Either insert one refused request at site 1 or omit it. Next, in both cases let site 2 make the same successful purchase, placing EY on slot 2. Both runs now have clockwise gaps $(1,1,1)$, gates YY, EY, EY, identical charges and a full jam. The refusal changes only the control record.
* The inserted request opened a trail from 1 to 0 on slot 0. It must extend to 2, then close to 1. The only YY edge is excluded from release. Its survival rules out extinction after that cut. Eventual takeover therefore has probability **one**.
* In the clean run slot 0 is lost with probability $1/3$. Given this loss let $h$ be the probability of recovery. The certificate gives $0.003228014309<h<0.003228014310$. Even without the certificate there is a positive chance of losing both remaining links. Propose `1 1 1 1 2 2 2 2` and prevent a replacement by a high price. The original coordination probability is $(2+h)/3$, about **66.7743%**. Before conditioning on the final sale, the two values at this particular prefix are about **95.1293%** without and **97.3443%** with the refusal.

Thus the local release rule can change outcomes even though it agrees with the uniform draw on an isolated clean jam. With independent uniform initial phases, retaining this history changes which successful tree is most frequent.

| Event from the original start | Joint release | Local enquiries |
|---|---:|---:|
| Tree missing slot 0 | 0.353471% | 0.348981% |
| Tree missing slot 1 | 0.351823% | 0.349064% |
| Tree missing slot 2 | 0.351414% | 0.359610% |
| Any tree | 1.056708% | 1.057655% |

These are unconditional probabilities, rounded separately. The chance of success on this small graph is low. Without copying errors no Y arises and extinction is certain.

## Reversibility, verification and limits

Every deterministic local transition $f$ with its choices fixed admits a reversible extension exchanging a fresh packet at local state $x$ with a spent packet carrying $(f(x),x)$. Leave inconsistent spent packets alone. This is an involution. It retains all the displaced distinctions at a cost. A stream of fresh packets, opportunity order, charges, blank initial control marks and room for discarded information are supplied. This construction does not make the projected population reversible in isolation or derive an arrow of time from an equilibrium substrate.

[KitScout.lean](KitScout.lean) checks 24 statements. They include replay of both eleven-move histories from the payment rules, the common veto, trail persistence conditional on local updates, the two alternate routes, the doubled-ring obstruction, the two-action regret bound and reversible extension. The graph-wide stochastic argument and correspondence to the physical accounts are written proofs. The numerical probabilities use integer verification in Python, outside Lean.

The [checker](kit_scout.py) enumerates 62,722 augmented states and 188,811 weighted branches up to resolution. It checks the marks against the actual vetoes and the work transitions against [the previous implementation](kit_tree.py). After the first cut the triangle has no cycle, so further control states can be omitted when computing physical outcomes. That reduction is applied only after a cut. The generator proposes four separate lower estimates at scale $10^{15}$. For every state and outcome the checker verifies the terminal values or the integer inequality $120L(x)\le\sum_y w(x,y)L(y)$ with outgoing weights summing to 120. Reachability of resolution from every state gives almost sure absorption on this finite graph. Iteration bounds each probability below by its estimate, and the other three give an upper bound. The interval widths are below $2\times10^{-12}$ for the initial average. The conditional examples use their own bounds. The static jam tests separately cover every reachable mark state before the first release on rings of 3, 6 and 9 sites.

From this directory run with Python 3.10+, C++17, Lean 4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The C++ [generator](kit_tree_certificate.cpp) is unchanged. The Lean file needs only mathlib.

~~~sh
out=$(mktemp -d)
c++ -O2 -std=c++17 kit_tree_certificate.cpp -o "$out/generate"
python3 -B kit_scout.py "$out/generate"
lean -j1 -DwarningAsError=true KitScout.lean
~~~
