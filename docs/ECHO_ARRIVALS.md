# How much repeated supply helps two rare changes meet?

For a population of 100, six arrivals per generation minimise the expected wait for a first combined birth among the even batch sizes tested. Paying for arrivals changes the answer. If each costs one fiftieth of a generation of waiting, four are best. Counting only arrivals, two are best.

## Two ways of supplying the same changes

Begin with 100 passive copiers. Keep the [first-birth model](ECHO_FIRST_BIRTH.md) at half the rare growth threshold with the same fee. In each generation k of the 100 places go to new arrivals. The other M = 100−k places are independently drawn offspring of the previous generation, so arrivals first reproduce in the following generation. Stop at the first birth combining payment with selective memory. New arrivals never carry both changes.

* A balanced batch contains k/2 of each single type.
* A uniform batch consists entirely of one single type chosen by a fresh fair coin.

Both supply the same expected number of each type. They differ in whether the two types arrive together. Across all even k from 2 to 98, balanced batches give a strictly shorter mean wait. At zero supply neither change can appear. At 100 arrivals there are no births.

| Arrivals per generation | Balanced, mean generations | One type per batch, mean generations |
|---:|---:|---:|
| 2 | 11,814–11,896 | 11,935–12,019 |
| 4 | 10,852–10,884 | 11,078–11,111 |
| 6 | 10,671–10,688 | 11,011–11,030 |
| 8 | 10,692–10,703 | 11,157–11,168 |
| 50 | 18,671–18,688 | 27,994–28,031 |
| 98 | 463,708–464,172 | 11,542,107–11,836,493 |

These are outward-rounded bounds on expectations. Individual waits can fall outside them. The economic comparison charges k arrivals even in the generation of the first combined birth. Each strategy uses the same batch size throughout.

## How the bounds work

Let B,C be current counts of the two single types. Write S = B+C and P = BC. For one locally born child let x,y be the probabilities of the single types after inheritance and s the probability of avoiding a combined birth. Given survival of all M births, the expected next S and P are

    E[S′ | survival] = M(x+y)/s + k
    E[P′ | survival] = M(M−1)xy/s² + Mk(x+y)/(2s) + J.

Here J is k²/4 for balanced arrivals and zero for a uniform batch. The cross term is identical because each batch supplies k/2 of each type in expectation. The [exact checker](../checks/verify_echo_arrivals.py) multiplies by sᴹ before averaging over surviving paths.

Use V = D − MS/2 − P until the first combined birth and zero afterwards. D is a trial constant chosen to keep V positive and its expected decrease nearly constant. Its value affects bound tightness. For every pre-birth state the checker bounds the one-step expected decrease between positive l and u. Summing over surviving paths bounds the mean wait from the all-copier start between D/u and D/l. Indeed the lower drift bounds the sum of survival probabilities, so survival tends to zero and the bounded remaining potential vanishes in expectation.

[Lean](../lean/mathlib/Unification/Signalling/EchoArrivals.lean) verifies the batch product identity and finite weighted summation of the drift inequalities. Python checks 504,798 state and supply combinations and compares all cost bounds. The limiting argument is given above.

Run `python3 -B checks/verify_echo_arrivals.py` at the root and `lake build Unification.Signalling.EchoArrivals` in `lean/mathlib`.

The [continued population comparison](ECHO_RESIDENCE.md) counts carriers after the first combined birth.

**Thesis.** The supply of complementary changes can compete for space with the descendants that bring them together. The optimum here depends on this fixed population budget. It concerns a first birth, with no guarantee of persistence or explanation of how the incoming changes originate.
