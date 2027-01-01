# Can a clock lineage survive by changing which two payments it copies?

[Lean](KitDescent.lean) · [Independent checks](kit_descent.py) · [Operating accounts](KIT_PAYROLL.md) · Matching one-time readings in two physical models

In this example the two copying rules spend the same energy on transmission. The chance of inheriting each job at either position is identical. Copy two consecutive receipts in local order and a mixed founder has a **68.45%** probability of having descendants at every depth. Copy receipts four places apart and this probability is **zero**. No rule checks whether two jobs differ.

Survival means reaching arbitrary depth in a supplied binary tree with fresh resources at each site. It says nothing about how much of that tree is occupied or how quickly. A group that stops reproducing can keep its internal movements.

## Reproduction, paid for twice

Use the three-loop [operating model](KIT_PAYROLL.md), with charges $13/14$ at **installation** and the job splits A and B at $5/7$ and $8/11$. These are roles, independent of which port comes first. Start with 12 fifths of a credit, the same balance that the parent pays for its child. The earlier one-round example gave both founders 18. Here no extra founding allowance is needed.

Each group has two available child locations. At each of its first two hits of 144 fifths after billing, set aside 132 for a child, export any excess and begin the next account at 12. Neither rotation restarts. Use a two-entry queue so the next account starts immediately, even if installation is pending. The first two central port-0 advances in each marker period can fill one public cell. The third can give each job a private receipt. Order private receipts by originating cycle, with the first physical slot first on a tie. A claim belongs to its originating account even when cleared later. Wait for the last clearance before spending it. A group unable to pay a bill shuts down this storage service. Its separately powered contacts remain live. An insolvent group cannot freeze the cluster by blocking a rung.

In units of $1/154$ the charge on move $k$ is $(143+ik)\bmod154$ with $i=44$ for A and $42$ for B. A left lead occurs when adding $i$ would wrap. Lean evaluates those inequalities, the public balances and the two ordered receipt strings. Positions below are counted in **receipts**, so empty cycles do not enter the count.

| Local account | Balance before withdrawal | Private A, B | Unlike pairs at offset 1, AB then BA | Unlike pairs at offset 4, AB then BA |
|---|---:|---:|---:|---:|
| Cycles 1–121 | 144 | 34, 33 | 44, 42 of 67 | 24, 24 of 67 |
| Cycles 122–250 | 145 | 37, 35 | 46, 46 of 72 | 28, 28 of 72 |

With the same preparation AA misses its first bill on cycle 91 and BB on cycle 50. Neither funds a child. The charges are important. The staggered AA control in [the operating comparison](KIT_PAYROLL.md#what-wins-and-what-does-not) can outproduce AB.

## One index and a separation

For each account, choose a uniform index on the cyclic receipt list. Fill the first child position with that receipt's job and the second with the job $k$ places further round. Spend those two distinct private credits for transmission. Use fresh independent choices for different offers. The inherited rule can be fixed throughout the lineage. The policy never queries job names when choosing an index.

Both positions individually sample the same empirical distribution for every fixed nonzero offset modulo the list length. If the first job is B with probability $b$, the second has the same probability. Write $J$ for the probability both are B. A mixed child has probability

$$p=2(b-J)=\frac12-2(b-1/2)^2-2(J-b^2).$$

For fixed parent orientation, the expected number of mixed children exceeds one precisely when the sum of the two within-child covariances is more negative than minus the sum of the squared marginal biases. The same criterion holds after averaging orientations here because the marginals are the same. One-dimensional statistics alone cannot decide survival.

For a cyclic binary word, the number of AB transitions equals the number of BA transitions at any fixed offset. Count A at the source and target and cancel AA. Every mixed child therefore starts in a fair orientation independently of its parent, conditional on success. Use a fair orientation for the founder. For offsets 1 and 4 the second success probability $q$ is identical for both orientations. Averaging the two first probabilities gives $p$, and the joint success probability is exactly $pq$.

If $s_n$ is the probability of a mixed descendant at depth $n$, then $s_0=1$ and

$$s_{n+1}=1-(1-p s_n)(1-q s_n).$$

The map is increasing on $[0,1]$. Iteration from one decreases to its largest fixed point. This is also the probability of mixed descendants at every depth by continuity of probability on decreasing events. It equals $\max(0,(p+q-1)/(pq))$ for the positive probabilities here.

| Receipt choice | $p$ | $q$ | Mean mixed children | Probability at all depths |
|---|---:|---:|---:|---:|
| Next | $43/67$ | $23/36$ | 1.28068 | $677/989$ |
| Fourth ahead | $24/67$ | $7/18$ | 0.74710 | 0 |
| Uniform distinct pair | $34/67$ | $1295/2556$ | 1.01411 | $2417/44030$ |
| Independent job labels | $2244/4489$ | $1295/2592$ | 0.99950 | 0 |

The third rule is equivalent to forgetting order by uniform shuffling before taking neighbours. The fourth draws labels independently from the empirical proportions and then pays from two distinct receipts of the requested types. There are always enough. All four rules have the same two individual marginals. In the distinct-pair case independent delivery loss at or above $2417/173669$ per child eliminates survival.

## What is inherited

Each successful installation uses the [local admission controller](KIT_FRONT.md) on the bridge and the two internal contacts. Equal markers persist, and mismatches can be repaired from the trial revenue. For any finite truncation there are finitely many offers and repairs. Active counts along connected edges stay within a bounded difference. A fixed outstanding park cannot coexist with unlimited progress elsewhere in that finite component. The same mutual-veto argument as for the operating accounts ensures completion for maximal engaged runs. The infinite statement takes the limit of finite genealogies. An actual infinite schedule additionally needs local progress. No common generation deadline is used.

The constants survive an open set of installations. The nominal A residues are 11 modulo 22, and B residues are 3 modulo 14. Hence even the closer B charge stays at least $3/154$ from a wrap. If each initial error plus 750 times the worst per-move split error is strictly below $3/154$, every lead through both offers is unchanged. In particular independent starting errors of $1/1000$ and split errors of $1/50000$ work together. Fixed loads in these inherited bands can be chosen rationally independent together with one across all sites. As in [the torus argument](KIT_FRONT.md#what-one-public-clock-leaves-free), keeping the contacts powered then allows two independent rotations per installed group even after reproduction ends. The rational centres give the same lineage law. No preference for irrational frequencies is established.

Receipt order can be kept in a finite buffer here. The model supplies that buffer, a uniform index source, two escrow slots, an initial mixed group, funded loops and available neighbours. It prices installation and transmission but does not derive a physical cost of implementing the sampler. It does not derive the choice of offset, prove an autonomous microscopic time arrow or show fixation. Even for the successful rule the expected fraction of mixed sites at depth $n$ is $((p+q)/2)^n$, which tends to zero.

## Verification

Run `lean -j1 -DwarningAsError=true KitDescent.lean` with Lean 4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and `python3 -B kit_descent.py` with Python 3.10+. Fifteen Lean results include the exact ledgers, offset counts, covariance identity and convergence of the four scalar recursions. Python separately rebuilds the two ordered lists, checks 64 perturbation corners and enumerates the cyclic offsets and both controls. The probability model, physical interpretation and continuous perturbation argument are written separately.
