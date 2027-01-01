# Which phase relationships does prediction select?

A receiver earns one point for correctly identifying whether repair occurred. We vary both its count rule and a coupling that acts on three cyclic registers. The winning reader uses parity. A different reader supports voluntary payments with fewer observations.

## Where the correlation comes from

Use the two failure rates from [three-way evidence](ECHO_TRIPLES.md). Each trial draws x and y independently and uniformly from m phase bins. A third register starts at z = 0. Its update is

    z′ = z + x + y + d + rL  (mod m).

The condition L is one during repair and zero otherwise. The offset d and response r are free to vary. Holding the condition fixed, subtracting the increment recovers z. The pair (x,z′) is uniform because for each x each output has exactly one possible y. The same holds for (y,z′). If z starts independently uniform instead, all three outputs stay independent. Preparing a reference register is a resource assumption.

Each output at phase zero reports failure with probability mf, independently gated given the phases. Other phases never report failure. This observation law is supplied, with f set by the condition. Feasibility limits m to 1 through 5 for these rates. Each flag has failure probability f and every pair is independent conditional on L. Three failures require x = y = 0 and d+rL = 0 modulo m. When aligned this gives probability (mf)³/m² = mf³. Otherwise it gives zero. Any fixed two flags therefore give no selection pressure on d or r. They still carry information through f.

## Competing rules

A four-entry table returns a guess for zero through three failures. The two conditions are equally frequent. We enumerate all 16 tables and all m² couplings at each size. The triple probability enters the mean guess with coefficient −a+3b−3c+d for table entries a,b,c,d. This explains why readers that ignore the third difference cannot reward this coupling.

| Phase bins | Best accuracy | Best with r fixed at zero |
|---:|---:|---:|
| 1 | 52.39% | 52.39% |
| 2 | 53.71% | 52.50% |
| 3 | 55.05% | 52.61% |
| 4 | 56.39% | 52.80% |
| 5 | 57.72% | 53.24% |

At five bins the four optima all have d = 0, a nonzero response and the same rule. Guess repair on even failure counts. The shift magnitude is undetermined among the four nonzero residues. Changing m also changes gate strength to maintain the marginal rate. This is no general law favouring more dimensions.

To test accessibility, allow a mutation to change one phase parameter to any other residue or flip one entry of the table. Choose uniformly among strictly improving neighbours until none remain. Exact path probabilities give 51.05% reaching the global optima from uniform starts and 56.41% from uniform offsets and readers with r initially zero. Twenty other terminal states trap the rest. This is selection on expected team accuracy with access to variations. The circuit, reference, condition input and selection process are supplied.

## A different task favours a different bit

Keep a winning coupling fixed. Draw independent triples conditional on one batch choice and apply the [voluntary support test](ECHO_SUPPORT.md) at continuation 0.9. A binary reader sends one bit per triple using the same deterministic table throughout. The payer can then use any rule on the batch of bits.

| Retained per triple | First viable number of triples |
|---|---:|
| Full failure count | 8 |
| Exactly two failures | 11 |
| Even failure count | 31 |
| Only two flags observed | 406 |

The last row follows from the 811 independent flag threshold. All seven nonconstant binary partitions up to label reversal were compared. Exactly two failures wins among them because this outcome is particularly rare without repair. The 8-triple result differs from the earlier 5-triple optimum because the phase mechanism cannot achieve every admissible triple law.

**Thesis.** A code that distinguishes two conditions most often can discard the evidence that makes cooperation sustainable. This example does not establish a biological pathway to the prepared register, or a thermodynamic cost for it.

[Lean](../lean/mathlib/Unification/Signalling/EchoPhase.lean) checks inversion, the count reader slope and the gate identity. Pair independence follows by counting. The [replay](../checks/verify_echo_phase.py) enumerates gate outcomes and joint strategies, sums improvement paths with rational arithmetic and tests payment feasibility using integer weights.

    (cd lean/mathlib && lake build Unification.Signalling.EchoPhase)
    python3 -B checks/verify_echo_triples.py
    python3 -B checks/verify_echo_phase.py
