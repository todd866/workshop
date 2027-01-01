# Can competition select a shared clock and keep a costly minority?

[Lean steps](KitBraid.lean) · [Event graphs](kit_braid.py) · [Cold contacts](KIT_DOCK.md) · [Earlier tree repair](KIT_REPAIR.md) · [Service accounts](KIT_LOAD.md)

Three loops all using the same private turn order can freeze. Put one different loop among them and all three can work indefinitely. In a population where the different order costs one sixth of its copying output, it spreads when rare and settles at **43.22%**. A second design that rescues the homogeneous groups as well removes this selective advantage. The costly order then dies out.

This gives one mechanism by which a common timing rule can coexist with private variety. It uses the same service dynamics as the tree model with a different connection procedure. We supply the ring, packets, local commissioning steps and copying market. We do not assume the existence of a whole-population tick.

## Assembly without a common starting phase

Orient a ring of $N\ge3$ funded YY triangles. Orientation specifies the two jobs at an edge. Each triangle has one of six invariant label permutations $t=(t_0,t_1,t_2)$ modulo three and starts at any of the nine cuts of its [autonomous cycle](KIT_DOCK.md). At internally level phase $p$ the left service stocks are $t_i-p\bmod3$. Define its private bit $b=0$ when $t_1-t_0=1$ and $b=1$ otherwise, all residues modulo three. This is the order of the two remaining labels. A simultaneous change of phase origin leaves it intact.

A candidate commissioning policy selects one of the three level cuts $p(t)$ for each permutation. A triangle parks on reaching that cut, within eight internal moves. Its local port remembers the phase at parking. When both ends of a contact are parked, they can mount its two rungs with the observed phase difference compensated at the interface. Equal increments from the parked phases therefore agree on that edge, including for the mixer. This is a supplied capability to compare the two references. The local decision of *which* cut to use is under selection.

The two rungs go from port 0 to 0 and 1 to 1, with respective loads $(q,k)=(2,1),(5,2)$. Use a warm mount at equal corrected phases, base store empty, service charges $(x,q-1-x)$. Two tables $X,Y$, each reading the ordered pair of private bits, specify the two left charges. All subsequent moves follow [the original funded rules](KIT_LOAD.md). Each triangle may start as soon as both its contacts are mounted. No site elsewhere must send permission.

The warm start costs energy. With service quanta worth $24/q$ and hardware priced at six, the two mounts require $6+12$ and $6+96/5$ units. Four earlier completed twelve-unit credits from the originating loop cover its outgoing pair. Set aside the 48 units separately per loop and let excess leave. Each triangle can collect four credits during two full internal cycles before parking. The initial stock, continuing input packets, conversion into service charge, and control logic are assumptions. No cold-rung reset or receipt from a future move is charged to this budget.

In a maximal execution, unfinished preparation cannot prevent progress indefinitely. Before all mounts, any running path has a parked boundary that cannot move yet. Unit differences across mounted rungs and internal links bound the moves possible in that path. Free preparation is finite. A next preparation or mount is available until all are done. For analysis one may commute any early post-mount advances past unrelated preparations, since neither endpoint can use an unmounted contact. This gives the same run from the common *accounting* cut of zero increments. It need never occur simultaneously.

## The convention that survives

Let $a=t_0-p(t)$ at a loop. In increment layer $n$, port 1 precedes port 0 exactly for $n=a\bmod3$. Neighbours with different $a$ eventually demand opposite internal orders at a layer where their two rungs complete a directed square. [Lean](KitBraid.lean) finds one by layer ten, for all choices of initial charges. There is no first vertex that can cross this obstruction, even if real moves from consecutive layers interleave.

Suppose instead every $a$ agrees. A directed cycle within a layer cannot use both port indices since all internal paths changing indices do so in the same direction. Only a full ring of rungs at one index can block. By the service ledger the left endpoint leads precisely when

$$ (x-nk)\bmod q\ \ge k .$$

Thus each rung type must exhibit both directions of precedence in every layer. If this holds, take the vertices with minimum completed counts. The required precedences there form an acyclic graph with a source. Higher neighbours permit catch-up. Conversely a directed cycle prevents any member from going first at that layer. The charge recurrence holds for arbitrary interleavings because every funded link completes its two payments for one layer before its next high. Adjacent counts differ by at most one, so indefinite operation entails unbounded progress at every site.

## The benefit of a private difference

A particularly simple pair of tables works.

| Neighbour bits | $X$ | $Y$ |
|---|---:|---:|
| 00 | 0 | 0 |
| 01 | 1 | 2 |
| 10 | 0 | 4 |
| 11 | 0 | 0 |

Any nonconstant cyclic word contains 01 and 10. They give opposite directions at port 0 on every layer. If an equal pair also occurs, the port 1 charges include $0,2,4$. Every shift modulo five then has at least one charge in $0,1$ and one in $2,3,4$. This proves sufficiency.

A constant or perfectly alternating word supplies at most two charge values at port 1. Each value lets the right lead only twice per five layers. Somewhere in five layers everyone requires the left to go first. This excludes any deterministic, rotation-equivariant charge assignment using only that bit word, even if it sees the whole ring. A constant or period-two input forces an output with period dividing two. The obstruction depends on the **work split**. Alternating directions in a single layer are easy. It is the five successive duties that fail.

Consequently the best such controllers, once calibrated, run on exactly

$$2^N-2-2\,\mathbf{1}_{N\ {\rm even}}$$

private words. With arbitrary initial origins the permitted private orders grow exponentially. This counts different preparations rather than independent new bits per cycle. Allowing additional asymmetry at commissioning changes the bound.

## Which programmes reach that ceiling?

Among $3^6$ marker maps and $2^4 5^4$ ordered-pair charge tables, exactly **1,500 out of 7,290,000** succeed on every serviceable word at every choice of the initial labels. Here the charge tables are restricted to the private bits. They cannot break the two exceptional symmetries by using absolute phases. The following counts apply at each fixed $N\ge3$.

1. Every opposite-bit pair of label permutations can be placed next to each other in a ring with a single exceptional bit. Thus $a$ must be the same for every permutation by the square obstruction. Exactly three marker maps remain, $p(t)=t_0-a$. Each can be implemented by waiting for the corresponding left stock on edge 0 at an internal alignment. The value of $a$ is free.
2. Test the two triples of inputs $\{01,10,00\}$ and $\{01,10,11\}$. A single exceptional bit forces each test in turn and every serviceable word contains one of them. For $X$ the mixed entries may differ with eight completions, or agree with both equal-pair entries forced opposite, giving two more.
3. For $Y$ a working triple must have cyclic gaps $1,2,2$ modulo five. If the mixed entries are adjacent, there are ten ordered choices and one possible third entry for each test. At distance two there are ten choices and two independent completions per test. This gives $10+10\cdot4=50$ tables.

The product is $3\cdot10\cdot50$. The winning policies maximise sustained work under any distribution giving positive probability to every labelled starting ring, at common commissioning prices. Under faithful copying of whole programmes proportional to expected output in repeated fresh environments, the ratio of a suboptimal type to a maximiser falls geometrically. This comparison assumes common policies within a ring. It is distinct from the private-type dynamics below.

## A finite work test and multilevel selection

A finite payment separates the two outcomes. In a failure some site is blocked by layer ten at the latest. The graph distance to every site is at most $\lfloor N/2\rfloor+2$ via port 0 and the internal triangles. The count bound therefore limits every site's post-mount moves to $10+\lfloor N/2\rfloor+2$. Assign each loop the receipts of its outgoing port 0 rung. It first pays for $12+\lfloor N/2\rfloor$ twelve-unit service jobs, then uses its next completed receipt for copying. It stops collecting there. A receipt requires a high and the matching low, hence a move at both ends. No failed ring reaches the copying receipt, while all living rings do. Any larger finite job count works as well. This market is a model choice. A shorter job can let a stalling group earn partial credit.

Fix a winning policy. In a large randomly assembled population, let $p$ be the fraction of private ones, $q=1-p$. Each successful zero supplies one copying unit and each successful one supplies $0<b<1$ after its extra maintenance. Use independent draws of the $N$ members. Descendants keep the private type and the next groups mix afresh. This is an infinite-population recursion indexed by reproduction, with no deadline on the internal dynamics.

Conditional on a focal one, failure requires all remaining members one or the unique alternating completion when $N=2m$. Thus

$$
S(p)=1-p^{N-1}-\begin{cases}
0 & N\text{ odd},\\
p^{m-1}(1-p)^m & N=2m.
\end{cases}
\qquad
p'=\frac{b p S(p)}{b p S(p)+(1-p)S(1-p)}.
$$

Within any productive mixed group the costly type loses share. Between groups the homogeneous majority earns nothing. At low frequency the costly type spreads despite its disadvantage. At $p=0,1$ all output ceases and the formula is undefined. There is no spontaneous appearance of missing types.

**Global convergence from the interior.** $S$ decreases strictly. In the even case the derivative of the failure probability is

$$(2m-1)p^{2m-2}+p^{m-2}\left[(m-1)q^m-mp q^{m-1}\right]\ \ge (2m-2)p^{2m-2}>0$$

by the tangent inequality for $x^m$ at $q$. So $bS(p)-S(1-p)$ decreases from $b$ to $-1$, with a unique zero $p_*<1/2$. The update is increasing. Indeed, condition on a working group, let $J$ be its number of ones and put $u=\log(p/q)$. The law of $J$ is proportional to the number of working words with that count times $e^{uJ}$. Differentiating the finite quotient gives $d\mathbb E[J]/du=\operatorname{Var}(J)>0$. The update is $b\mathbb E[J]/(N-(1-b)\mathbb E[J])$. Thus it cannot overshoot the fixed point and the sign of the gain gives convergence.

For $N=3$ use ten copying units against twelve, so $b=5/6$. Then $p'=5(1+p)/(17-p)$ and $p_*=6-\sqrt{31}$. For large groups at fixed $b$, the equilibrium satisfies $(1-p_*)^{N-1}\to1-b$. Indeed $p_*^{N-1}$ and both alternating terms vanish uniformly for $p_*\le1/2$, since $p_*(1-p_*)\le1/4$. Taking logs gives

$$\lim_{N\to\infty}Np_*=-\log(1-b).$$

At $b=5/6$ the expected number of costly members in an assembled ring tends to $\log6$, about 1.79. The fraction of assembled rings that work tends to $b$. Large state capacity and selection for extensive diversity are different claims. This model retains a small minority on average as group size increases.

## A competing repair that removes the minority advantage

Give each loop a temporary bit initially equal to its own private bit. Each site makes one atomic attempt on the four consecutive temporary bits at offsets $-1,0,1,2$. If these read $a,b,a,b$, flip the second bit. Otherwise leave it alone. The original private type is untouched. Readiness and overlapping writes require local arbitration. This extra interaction breaks symmetry through event order. A fully simultaneous sweep need not work.

Every admitted flip leaves $a,1-b,a,b$, containing both an equal and an unequal pair. If the ring was exceptional, every first attempt is admitted. Thus after one attempt per site every order gives a serviceable word. For $N=3$ the repeated index in the window is read consistently. The four-site decision can take place once the four marker bits are available. An edge mounts only after both ends have attempted and reads their final temporary bits. Later attempts can read already fixed bits. There is no whole-ring release pulse.

Using those bits for $X,Y$ rescues every ring. For equal relative copying prices across designs, the repaired population has $p'=bp/(bp+1-p)<p$ throughout the interior. The costly type tends to zero. This comparison grants the four-site controller its extra mechanism. It makes no optimality claim after charging for arbitration. The result addresses assembly of a new or recommissioned ring. It does not implement an autonomous restart of already stalled devices without access to fresh service and preparation.

## Checks and limits

[Python](kit_braid.py) tests the marker cuts, enumerates the tables and checks the repair invariant on all binary words of lengths 3 through 11. It reuses the actual [payment transition](kit_load.py) and [autonomous cycles](kit_dock.py) to traverse 286 post-mount event graphs, totalling 154,051 states counting multiplicities. These include every three-loop bit and offset assignment, common-offset four-loop cases and repairs of the exceptional inputs. An independent finite count of surviving groups checks the selection equation at rational frequencies for sizes 3 through 12.

[Lean](KitBraid.lean) checks 13 steps including the duty obstruction, conflicting offsets, the four-site switch, the power inequality for even groups and the three-loop selection comparisons. The graph reduction, table count, whole population limit and protocol comparison rely on the written arguments and finite checks. From this directory use Python 3.10+ and Lean 4.36.0 with mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 on the search path.

    python3 -B kit_braid.py
    lean -j1 -DwarningAsError=true KitBraid.lean

The phase stock rotation on a working link is reversible. The commissioning registers, discarded energy and copying market make this an open-system model. We still supply a local alphabet of phases, autonomous loops, the permissible marker and charge rules and a prepared energy supply. Deriving those from a closed reversible system is open.
