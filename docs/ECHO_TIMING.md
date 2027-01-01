# Does timing information transfer between yeast experiments?

At a 192-minute period, knowing whether a reading came early or late in a medium helped predict the other experiment when its effect was allowed to reverse between media. Transferring half of that interaction improved mean squared error in all eight comparisons. Transferring the full effect helped in five. A single timing effect shared across media helped in two at either strength.

This is an exploratory comparison between experiments 11 and 47 in [Duveau et al. (2024)](https://doi.org/10.7554/eLife.88750). Both alternate sorbitol at 2% glucose. We used the experiments in both directions and examined the results before choosing the transfer fractions. The eight comparisons reuse the same chambers. They are four counting conventions times two directions. A win refers to average error across target chambers. Individual chambers can lose.

## Separating two uses of one timing bit

Write a,b,c,d for the early and late means in ON, followed by the early and late means in OFF. The source experiment supplies two baselines, one per medium. The timing coefficient is (b−a+d−c)/4. It adds the same late shift in both media and subtracts it early. The interaction coefficient is (b−a−d+c)/4. It adds the late shift in ON and subtracts it in OFF, again reversing early. Each correction uses the same binary early or late observation.

For either correction, let x be the source coefficient, y the target coefficient and f the fraction transferred. The decrease in mean squared error across the four balanced bins is

    f x (2y − f x).

The other correction and the medium baselines drop out. This gives the same incremental benefit if the other correction is already present. For nonzero x a positive fraction helps exactly when f < 2y/x. The smallest such upper bound across comparisons sets the common limit. Opposite signs rule out every positive fraction. The [Lean module](../lean/mathlib/Unification/Signalling/EchoTiming.lean) proves the loss identities and sign test. The [checker](../checks/verify_echo_timing.py) compares them with directly scored predictions using rational arithmetic.

| Period (min) | Timing full | Timing half | Interaction full | Interaction half |
|---:|---:|---:|---:|---:|
| 48 | 4/8 | 4/8 | 1/8 | 2/8 |
| 96 | 5/8 | 7/8 | 4/8 | 6/8 |
| 192 | 2/8 | 2/8 | 5/8 | 8/8 |

The common upper limit for the interaction at 192 minutes lies between 0.65599 and 0.65600. Repeating the calculation after omitting any one chamber from either experiment reduces the worst limit to between 0.31352 and 0.31353. Thus a quarter of the interaction still helps on every such omission. At 96 minutes timing alone has a limit near 0.07579 before omissions. All other combinations lack a common positive fraction. Only the 192-minute interaction retains one under every omission.

## Sampling and scope

Join Figure 2a with Figure 2 supplement 2 using the [half-cycle analysis](ECHO_SYMMETRY.md) keys, frame bounds and counting choices A through D. Keep complete constant-label switch blocks with exactly P/12 samples six minutes apart for a period P in minutes. Split the internal six-minute windows equally into early and late halves, discarding the middle window. At 48, 96 and 192 minutes this gives 1, 3 and 7 windows per half. Shorter periods lack two such windows. Average within each bin over blocks, then weight chambers equally. Chamber counts for experiments 11 and 47 are respectively 2 and 5, 3 and 5, then 3 and 4.

Timing here means position in a sampled block. A clock following the imposed schedule can supply the bit. The analysis does not establish an internal clock, learning, a metabolic saving or an advantage on independent future data. A stronger test would fix the decision rule before applying it to a fresh experiment.

```sh
curl -fLo fig2.zip https://pmc-oa-opendata.s3.amazonaws.com/PMC10990491.1/elife-88750-fig2-data1.zip
curl -fLo fig2s2.zip https://pmc-oa-opendata.s3.amazonaws.com/PMC10990491.1/elife-88750-fig2-figsupp2-data1.zip
python3 -B checks/verify_echo_timing.py fig2.zip fig2s2.zip
cd lean/mathlib
lake build Unification.Signalling.EchoTiming
```
