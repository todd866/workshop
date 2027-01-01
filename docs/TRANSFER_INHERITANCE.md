# Can an initially balanced population acquire a useful three-way correlation?

Three local switches begin as independent fair bits. Groups that pay the next charge enter a common parent pool. Copying whole configurations lets a correlation accumulate even though every individual bit and every pair remain uniform. Taking each switch from an independent parent erases the correlation in one generation.

## Where the difference comes from

Use the [three-contact loop](ECHO_LOOP.md). Draw three independent fair phase signs afresh for each group. Each edge compares its endpoints by XOR and flips the result according to its inherited switch. The result specifies the sign of a separate resource flow. No gate observes the other two switches. Closing the loop cancels the phase signs in the XOR of all outputs. Each compatible triple has two phase preimages by EchoLoop.reconstruct and EchoLoop.closed. Cutting the last edge to a fresh fourth phase makes all eight outputs equally likely for every configuration.

Use the [shared account](TRANSFER_BUFFER.md) with capacity and upkeep both three. Only a strictly positive net receipt after opening the gates restores the three credits. Reading errors are independent with probability e. The respective probabilities of funding another round for odd and even switch parity differ by

    (1−e)(10e²−8e+1)/4.

Below about 15.51% reading error odd configurations do better. Above that threshold up to 50% even configurations do better. Cutting the loop eliminates the distinction.

## What passes to the next generation?

Assume a large population with proportional representation among funded groups. Each new group starts full and takes its switches from these parents. This is a frequency model. It leaves the cost of replacing failed groups outside the account.

Label the higher and lower funding probabilities u and v. Let z be the frequency of the better class minus that of the worse. Initially z = 0. Selection multiplies each class by its funding probability, preserving uniformity within each class. Normalising gives (z+s)/(1+sz) with s = (u−v)/(u+v).

| Copying rule | Fraction r of parental contrast retained |
|---|---:|
| Copy one group | 1 |
| Choose independently at each edge between the same two independent parents | 1/4 |
| Draw a fresh independent parent at every edge | 0 |

In the middle case two of eight masks copy one parent throughout. Each split mask takes independent uniform proper subsets. Independent switch mutations with probability m in [0,1/2] multiply contrast by (1−2m)³. With q = r(1−2m)³ the recurrence becomes

    z next = q(z+s)/(1+sz).

Every generation after the first has z ≥ qs. For s > 0 the update maps [0,1] into itself and contracts distances by at most q(1−s²), so it converges to a unique equilibrium there. At s = 0 the balanced start remains balanced. Repeated selection cannot accumulate a preference in newborns if q = 0.

## Fraction of odd configurations after six generations

Starting fraction 50%. Switch mutation probability 5% per edge.

| Reading error | Whole group | Two parents | Separate parents |
|---:|---:|---:|---:|
| 0% | 64.96% | 51.58% | 50% |
| 10% | 55.01% | 50.49% | 50% |
| 25% | 43.38% | 49.35% | 50% |

The [linkage comparison](TRANSFER_LINKAGE.md) lets the copying modes compete for recruitment.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferInheritance.lean) checks the funding difference, mask averaging identity, mutation factor, selection algebra, persistence bound and distance identity. The probability interpretation, mask count and convergence argument are on paper. [Exact checks](../checks/verify_transfer_inheritance.py) enumerate local phases, readings, switches and the two-parent masks. They compare the full distribution with the recurrence over six generations at 45 parameter settings and check the cut loop. Run python3 checks/verify_transfer_inheritance.py and, under lean/mathlib, lake build Unification.Signalling.TransferInheritance.

**Thesis.** A shared economic constraint can select a relationship that none of the individual parts reports on its own. Retaining that relationship requires some joint inheritance. The model supplies the loop, local comparison rule and inheritance channels. It does not derive their origin.
