# Can a rare group establish a new sharing convention?

Under the [stock reading model](TRANSFER_MISREADING.md), a convention can resist invasion yet fail to spread from rare founder groups of every size. At 62% pooling and price 5000, even founders using different rules have negative average gain relative to unaffected sharers whenever anyone adopts a nonempty refusal rule. This holds for both schedule classes, every truth probability and every mixture of common and independent interruptions. It concerns initial expected growth under global competition.

## A local advantage can conceal a global loss

Take the rule that declines the fourth clockwise exchange on readings 2 or 3, with a shared interruption and truth probability 0.1. Place twenty carriers among twenty-two members. The table compares their mean score with two baselines in the earlier scaled loss units.

| Schedule | Against own group mean | Against unaffected sharers |
|---|---:|---:|
| 1, 3, 7, 5, 9 | +8.6015 | −2358.63 |
| 1, 3, 7, 9, 5 | +8.5371 | −2341.74 |

[Correction](TRANSFER_SEATING.md) to the previous table. Both group coefficients require a factor of 22 when converting one initiator’s effect on group mean to a frequency coefficient. Carriers outperform their group mean for every mixed size from 1 through 21 in both schedules. The earlier claim of opposite local signs at twenty carriers is withdrawn.

For the second schedule the rule also resists invasion when universal. Its carriers can therefore outperform their immediate neighbours while losing ground across the population. The local comparison alone supplies no mechanism for protecting group reproduction.

## Rare founder test from symmetry

**Setup and assumptions.** Under global competition with positive fitness affine in expected pooled score, unrelated groups contain only unconditional sharers (baseline score $0$). Rare founder groups contain $k\in\{1,\dots,22\}$ identical mutants and $22-k$ sharers placed uniformly at random across the $22$ positions independently of initial stocks. Because mutant groups are rare, the population mean approaches the unaffected-resident baseline, so a $k$-founder cohort has a positive initial growth advantage exactly when its expected score $u_M(k)$ is positive. We assume the same payoff map as the i.i.d. environment, with marginal mutant gain $D(p)=a+bp$ over a sharer and mean group welfare $W(p)=cp+dp^2/2$.

**Derivation.** By stock-independent uniform placement, mutants in a $k$-mutant group share expected score $u_M(k)$ and sharers share $u_S(k)$ ($u_S(0)=0$), with within-group average $w(k)=\frac{k}{22}u_M(k)+\frac{22-k}{22}u_S(k)$ and $w(22)=u_M(22)$. At i.i.d. mutant frequency $p$, a uniformly drawn focal member faces conditional co-mutant count $M\sim\mathrm{Bin}(21,p)$ placed uniformly among the other $21$ positions, giving $U_M(p)=\mathbb{E}[u_M(M+1)]$ and $U_S(p)=\mathbb{E}[u_S(M)]$. Averaging over the focal type yields $W(p)=pU_M(p)+(1-p)U_S(p)$. Solving with $D(p)=U_M(p)-U_S(p)$ gives
$U_M(p)=W(p)+(1-p)D(p)=a+(b+c-a)p+\left(\tfrac{d}{2}-b\right)p^2.$
Since $\mathbb{E}[M/21]=p$ and $\mathbb{E}[M(M-1)/420]=p^2$, uniqueness of degree-$21$ Bernstein coefficients yields, for every $k\in\{1,\dots,22\}$,
$u_M(k)=a+(b+c-a)\frac{k-1}{21}+\left(\frac{d}{2}-b\right)\frac{(k-1)(k-2)}{420},$
with $u_M(1)=a$ and $u_M(22)=c+d/2=W(1)$.


## Mixed founders

Let a founder's rule be drawn independently from any distribution over the 32 rules. For its mean response vector u, the intercepts a and c are linear in u. The interaction terms b and d are the quadratic forms of the [pooled and group matrices](TRANSFER_REPERTOIRE.md). Under a common interruption, compute these coefficients separately for the two channel states and average.

For k ≥ 2 form a pair score by replacing a and c in the founder formula by the average of the two rules' intercepts and replacing the quadratic terms by the corresponding symmetric bilinear terms. Average that score over all distinct pairs of founders. This gives the exact mean founder score even for fixed counts of each rule. To see why, average both constructions over independent rule draws. They agree for every distribution by linearity and independence. Both are degree-k multinomial averages over the rule counts, whose coefficients are unique by homogeneity. For k = 1 the score is a.

For each schedule class the check covers every unordered pair including repeats and every size from 2 through 22. It also checks all singletons. Except for pure sharing, all three quadratic Bernstein coefficients in truth probability are strictly negative for each independent-interruption score. The common-interruption score joins the same two endpoints, so the bound persists under mixing. The result for mixed cohorts concerns their mean. It does not imply that each lineage within a cohort loses.

The [contest model](TRANSFER_CONTEST_SCALE.md) connects local takeover to spread between groups.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferFounders.lean) checks the endpoint, within-group, expectation and pair algebra after clearing denominators. [Exact arithmetic](../checks/verify_transfer_founders.py) checks the signs and local comparison. The exchangeability and multinomial arguments are on paper. The script stores d/2 as its fourth coefficient.

    python3 checks/verify_transfer_founders.py
    cd lean/mathlib
    lake build Unification.Signalling.TransferFounders

**Thesis.** Persistence of a shared rule and its acquisition impose different constraints. This negative result leaves open directed placement, a different resource environment, or replacement within groups. It assumes random seats, the same stock prior as resident groups, and independent group formation with respect to stock.
