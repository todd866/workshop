# Two oscillators held in contact: a search over many combinations

[`CoupledOscillators.lean`](../../lean/dimensional-unification/DimensionalUnification/Hangs/CoupledOscillators.lean) proves, one relation at a time, that two
detuned sets of prime modes have near resonances of many modes. It does not show that anything forms when many relations act at once. These runs look at that.

**What a run is.** Two sets of modes, `A` and `B`, under the lock rule of [`../hysteresis_programs`](../hysteresis_programs/README.md), exact in whole numbers,
no random numbers, every run undone bit for bit at the end. Two things are added:

* `top`: the most modes a relation may join. `2` is pairs only; then threes, fours, and so on up to no limit.
* `l`: a relation of `m` modes has the window `w * l^(m-2)`, so its coupling falls by `l` for each mode more.

**What is tried.** For each number of modes (8 to 14) and each seed, a fixed rule picks the two sets from the first 40 primes. Each is run for every `top`, `l`,
supply `S` and start, and again for the backdrop: the same numbers moved off the primes by a fixed irrational rule. The backdrop ranks what is special to
primes. It is not a test to pass.

    python3 run.py OUT --jobs 8 --seeds 0:1000      # can be stopped and started again; finished units are skipped
    python3 sum.py OUT                              # one table, and the held relations nearest to resonance as leads

**What this is not.** The lock rule and the window rule are made up. A lead from here is something to prove in Lean, not a result.
