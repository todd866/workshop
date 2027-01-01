# Does keeping more combined readers pay?

Under uniform random pairing, the [ten-generation report rule](ECHO_PROCEEDS.md) keeps more combined readers than any fixed balanced admission size tested. Yet admitting eight every generation earns more total net accuracy when entry is free. This holds even if the report rule itself costs nothing.

Keep the maximum 65–35 split and the passive start. Compare expected time averages over any horizon T ≥ 20,000. Sum the 100 readers' fractions of correct decisions less gate fees, measured against narrow copiers. One score unit is 2⁻⁴⁴ of a correct decision. Add an external charge per newcomer in the same units, without changing reproduction.

| Entry price | A fixed rule that earns more than the report rule |
|---|---|
| 0 to 10 million units | Eight newcomers |
| At least 1,400 million units | Two newcomers |

These intervals are sufficient. The intermediate prices remain unresolved. The guaranteed free-entry gap is small, over 30 million units or about 0.0000017 of a correct decision per population per generation. The reproductive pool always totals 100. Net accuracy is a separate account. Turning that score into growth or energy requires an additional mechanism.

## Who meets whom

Write X for payer count, D for paying reset readers, N for nonpaying copiers and y = X−50. Use the [gate savings](ECHO_SPONSOR.md) A, B, G with fee c = 900000000 and K = G+A−B. Uniform matching gives each nonpayer probability X/99 of meeting a payer. Expected score before entry charges is

    C + (A+B−c)y − (G+A)y²/99 + (G−B)D + (A−KX/99)N,
    C = 50(B−c−A) + 2500(G+A)/99.

Two payers meeting each other buy the second slot twice. Two nonpayers meeting each other have no second slot. The quadratic term measures the loss from imbalance. A balanced influx reduces that loss. Keeping more paying reset readers raises one term in this account while leaving the others free to change.

## How large can the imbalance be?

Given realised contests let t be the weighted payer frequency and z = 100t−50. For M local births set a = M/100 and b = M(M−1)/10000. A binomial draw plus balanced arrivals gives conditional next moments

    E[y′] = az,     E[(y′)²] = 25a + bz².

Before drawing contests the mean of z differs from y by at most 0.002. Each reader's expected weight differs from one by at most 0.00002 from the paired payoff table. Conditional on matching, the 50 independent pair transfers contribute at most 50 × 0.3² = 4.5 to the variance of z. Thus E[z²] lies between y²−0.2 and y²+0.202+4.5, by squaring the mean bounds and adding variance.

Let η = 98r/4 with mixing rate r and H = 1.00002. Both D and N satisfy the [joint-count bound](ECHO_RESIDENCE.md) with expected next count at most aH times current count plus η for fixed admissions. Complementing both traits gives the bound for N. For the report rule use a = 0.98 as an upper bound before conditioning on reports. Hence mean D is at most η/(1−0.98H) and mean N at most (η+100/T)/(1−0.98H). The extra term pays for the initial copiers.

Write R for the expected fraction of restricted decisions. The [report union bound](ECHO_REPORT_WINDOW.md) gives R ≤ 10(1−p) mean D < 0.033 for miss probability p. Averaging over time and outcomes, the report rule obeys

    0.06 mean y ≤ 0.002 + 2R,
    (1−0.8742) mean y² ≥ 23.5 − 0.8742 × 0.2 − 2500/T.

Indeed the additional four births change the conditional first moment by at most 0.04 × 50 on restricted decisions. The second moment is increasing in M for each realised z, so use at least 94 births. The starting y is −50. These estimates allow the report and the transfer to depend on the same encounter.

For a fixed rule the corresponding lower bound on mean y is −(0.002+50/T)/(1−a). The upper bound on mean y² is [25a+b(0.202+4.5)+2500/T]/(1−b). Use the N bound with the fixed a and drop the nonnegative D bonus for the lower score.

The report score is at most C−2148 million. The eight-entry score is at least C−2118 million and the two-entry score at least C−7513 million. The report rule admits 6−4R ≥ 5.868 on average. Subtracting the entry bills gives the two comparisons.

[Lean](../lean/mathlib/Unification/Signalling/EchoDividend.lean) checks the score identity, binomial expansion, rounded imbalance bounds, admission count and price inequalities. The conditional estimates and time averaging are on this page. The [exact checker](../checks/verify_echo_dividend.py) compares the score to direct matching at the corners for every payer count and checks the bounds with rational arithmetic.

Run `python3 -B checks/verify_echo_dividend.py` at the root and `lake build Unification.Signalling.EchoDividend` in `lean/mathlib`.

**Thesis.** Repeated exchange can preserve a useful association while reducing what the population earns overall. An account of how receivers arise needs to specify which benefits return to whoever maintains the receiver.
