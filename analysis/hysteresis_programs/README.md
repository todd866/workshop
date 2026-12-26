# Runs of hysteresis programs

[`Hangs/Hysteresis.lean`](../../lean/dimensional-unification/DimensionalUnification/Hangs/Hysteresis.lean) defines the programs: piles of locks on relations
between prime modes. Here such locks are let loose on the first `n` primes, to see which last. The arithmetic is exact, and the start is a state of the
whole's own history. There are no random numbers. After every run all the locks are undone, and the start comes back bit for bit.

**The rule.** Fresh modes come in at `S` for each unit of label. One that stands near zero can take a lock, once. If any stands ready, the relation nearest
to zero that has a mode of its own is locked. A held relation that has drifted out of its window is locked again if a fresh mode stands ready, and is
let go if not. Nothing in the rule says that slow relations are to be preferred.

**What comes out** (`n = 10`, window `0.3`, 400 units of label, the last eighth of the run, 12 starts for each `S`):

| `S` | relations held | dimension | their drift | let go, for each lock |
|---|---|---|---|---|
| 1 | 0.2 | 9.8 | 0.7 | 1.0 |
| 2 | 0.7 | 9.3 | 0.14 | 0.99 |
| 4 | 1.5 | 8.5 | 0.063 | 0.95 |
| 8 | 3.1 | 6.9 | 0.019 | 0 |
| 16 | 4.0 | 6.0 | 0.11 | 0 |
| 32 | 3.4 | 6.6 | 0.36 | 0 |
| 64 | 3.5 | 6.5 | 0.88 | 0 |
| 256 | 3.1 | 6.9 | 1.5 | 0 |

* **Too few fresh modes:** relations are caught and let go again, and nothing lasts.
* **Too many:** the first relations caught are kept for good, good or bad. Their drift is the same at the end as at the start.
* **In between:** the fast relations are let go and the slow ones stay. At `S = 8` the drift falls from `0.26` in the first eighth to `0.019` in the last.

The same three cases show with 7 and 12 modes and with half the step. With half the window, twice as many fresh modes are needed, since each lock lasts half as long.

**What this is not.** A model of the universe. The rule is made up, a few modes are watched, and it could be expected of any rule where what costs less is kept more easily. How
many relations can be held at once comes from asking that each has a mode of its own. The supply `S` is put in by hand.

**How to read `S`.** A fresh mode that is used is a record. By the core's axioms energy pays for records and area counts them. So `S` is the energy that comes in, over
the temperature and over the record that one fresh mode takes. The strength of gravity is not in it (`same_record` in `Hysteresis.lean`): it says how much area the records make.
It would matter where the area is set instead, or where energy pulls. Neither is in these runs. The pull is in `form`, below.

**Paid for in energy.** If a fresh mode has as many quanta as the mode it takes over from, the lock moves none. It is then free and possible (`equal_occupation` in
`Hysteresis.lean`), and the cost is that of filling the fresh mode, `log r` for each quantum. Here energy comes in at a set rate, every fresh mode has one quantum, and each has
to be paid for. The next prime always costs more than the last. `n = 10`, 4,000 units of label, 12 starts for each rate:

| energy for each unit of label | relations held at the end | their drift, first eighth to last | let go at the end, for each lock |
|---|---|---|---|
| 8 | 0.3 | 0.21 to 0.13 | 1.0 |
| 16 | 0.9 | 0.085 to 0.046 | 0.98 |
| 32 | 2.3 | 0.067 to 0.012 | 0 |
| 64 | 2.6 | 0.061 to 0.018 | 0 |
| 128 | 3.2 | 0.14 to 0.12 | 0 |
| 256 | 3.7 | 0.39 to 0.38 | 0 |

The same three cases again. **A caution:** a phase cannot be sharp when the number of quanta is. So one quantum in each is to be read as an average, and then a lock is free on
average only, and `possible` can fail for a part of the wave. With more quanta in each mode that part goes to zero
(`Lock.nearly_possible`), and each fresh mode costs so many times more. How fast is not worked out.

    gcc -D_GNU_SOURCE -O3 -march=native -o programs programs.c -lm
    bash many.sh 10 0.3 0.004 out && python3 sum.py out
    bash many.sh 10 0.3 0.004 paid 4000 1 && python3 sum.py paid 4000

## Programs that fall and lock: `form`

300 things pull each other by Newton's law in three dimensions, which is the slowing of clocks with depth in its weak form, while space opens at a set rate at first. **Each thing is a program:**
`n` prime modes of its own, with one to three quanta in each. No two share a mode.

**Nothing says which locks are made but the match of energies.** When two things close on each other, a lock can take a relation between any of their `2 n` modes, a mode `q` in it, and a fresh empty
mode `r`. It takes the quanta over as `Hysteresis.lean` says, and its cost is `J_q (log r - frequency k)`. It is made if that takes up the energy at which the two close, to within twice the coupling `K`
(`CoupledOscillators.goes_over`: then at least half goes over). If no relation fits, they fly past each other. A relation that would leave a mode with fewer than no quanta is not allowed.

The share of things in clumps of three or more at the end, in the mean of 6 starts (`K = 0.0005`, error of the mean about `0.02`):

| modes in each thing | pull 0.3 | 0.6 | 1 | 2 | tries that lock, at 1 |
|---|---|---|---|---|---|
| no locks | 0.06 | 0.16 | 0.24 | 0.43 | |
| 1 | 0.06 | 0.16 | 0.26 | 0.43 | 0.01 |
| 2 | 0.05 | 0.20 | 0.29 | 0.45 | 0.05 |
| 3 | 0.07 | 0.26 | 0.30 | 0.53 | 0.15 |
| 4 | 0.09 | 0.30 | 0.46 | 0.63 | 0.41 |
| 5 | 0.10 | 0.35 | 0.63 | 0.77 | 0.58 |

* **Things of one mode gather no more than things that cannot lock. With each mode added, more gather.** The number of relations between two things goes up as `3 ^ (2 n)`, and with more of them it is
  likelier that one costs what the fall gives.
* **It is the relations of many modes that do it.** Leave each thing its 5 modes, but let a relation join only two: at a pull of 1 the share falls from `0.63` to `0.24`, which is that of no locks.
  Up to three: `0.35`. Up to four: `0.43`.
* **A stronger coupling does with fewer modes.** At ten times the coupling, 1, 3 and 5 modes give `0.29`, `0.57` and `0.72` at a pull of 1.
* **The coupling may get weaker with each mode that a relation joins**, as it does in ordinary systems. Weaker by a half for each after two, 5 modes give `0.48`. By `0.3`: `0.36`. By `0.1`: `0.31`.
* **The pull sets the kind of universe.** With 5 modes and ten times the coupling: at `0.3` nearly nothing gathers, near `0.6` there are about 20 clumps of different sizes, and at 1 and above most are in one
  lump. Run four times as long (one start), at `0.6` there are still about 19 clumps, with 185 of the 300 things in them, and at 1 there is one of 251.

Every one of these runs is undone bit for bit. What the fall gives up is in the modes, to three parts in a thousand up to a pull of 2, and to one in a thousand up to 1. Half the time step gives the same picture.
How often two things in contact get a try matters more: twice as often gives `0.79` and half as often `0.63`, for `0.72` (5 modes, pull 1, `K = 0.005`), and more modes gather more in all three.

**The pieces grow.** The author (23 December 2026): "It's a big jigsaw puzzle with high dimensional programmable joins." Up to here a join draws on the modes of two things only, however big the clumps they are
in. Now let it draw on the modes of whatever touches either of the two as well, up to ten modes in all (`-DPOOL=10`). Then a clump is one piece, with the modes of all that is in it. Share in clumps at a pull of 1:

| modes in each thing, coupling | of the two only | up to 4 modes | 6 | 8 | 10 |
|---|---|---|---|---|---|
| 1, `K = 0.0005` | 0.26 | 0.26 | 0.30 | 0.36 | 0.39 |
| 1, `K = 0.005` | 0.30 | 0.38 | 0.49 | 0.51 | 0.53 |
| 2, `K = 0.0005` | 0.30 | | 0.34 | 0.50 | 0.54 |
| 2, `K = 0.005` | 0.39 | | 0.59 | 0.66 | 0.70 |

* **Things of one mode, which hardly gather by themselves, now do.** Each lock that is made gives the piece more modes for the next one.
* **They also stay.** With one mode in each and `K = 0.005`, the share goes up to about `0.47` as things first fall together. Then it goes back to `0.30` if a join draws on two things only. With ten modes it goes to `0.59`
  and stays at `0.53`.
* **It is again the relations of many modes.** Draw on ten modes but let a relation join only two, and the share is `0.32`.
* The pull still has to be there: `0.08` at a pull of 0.3, `0.29` at 0.6. Half the step gives the same (`0.28` and `0.54`). At a pull of 2 it is `0.85`, for `0.46`.

**Where the coupling comes from** (last argument, `S`). `CoupledOscillators.strength` couples each mode `p` by itself with `p^(-S)`, and a relation takes the product. The shares are then, for `K = 0.5` at a pull of 1, in the mean of 4 starts:

| `S` | 1 mode | 5 modes | 1 mode, clumps are pieces | 2 modes, clumps are pieces |
|---|---|---|---|---|
| 0.1 | 0.35 | 0.66 | 0.53 | 0.65 |
| 0.2 | 0.27 | 0.33 | 0.30 | 0.36 |
| 0.3 | 0.24 | 0.25 | 0.24 | 0.25 |
| 0.5 | 0.24 | 0.24 | 0.23 | 0.24 |

**So at the fold, `S = 1/2`, nothing here locks.** That does not go against `locks_never_run_out`, which lets a lock take any modes at all. Here every thing has modes of its own, so most are high ones, in the thousands, and
the fresh one is higher still. Each is coupled by a few hundredths or less. As an estimate, what more modes add to the choice goes by `1 + 2 p^(-S)` for each. To make up for that at the fold, a piece would need modes in number
about as the root of `p`, far more than the ten that can be searched here. Which modes things have, low ones shared or high ones of their own, is therefore what to look at next.

**What is put in.** The coupling, and that it is there when two things touch. The time of a try. That a lock is made for certain when at least half goes over, and that the fresh mode then leaves, so that the
lock does not come undone. That empty modes never run out. That the energy in the modes is a small part of what a thing weighs, so the pull of it is left out. The rate at which space opens. What counts as touching.

**What is known already.** Gravity's clumps have to shed energy to settle. That molecules with more ways to vibrate stick together more readily when they meet, for the same reason, is standard in chemistry. What is
new here is only that the ways to take it up are relations between prime modes, each a reversible lock.

    gcc -O3 -march=native -ffast-math -o form form.c -lm
    ./form 300 1 5 0.0005 10 1e6 >> out && python3 fsum.py out

`-DJOIN=2` lets a relation join two modes at most, `-DPOOL=10` makes a clump one piece, `-DFALL=0.5` halves the coupling for each mode after two, `-DTRY=32` tries twice as often, and `-DSH=11 -DTRY=128` halves the step.
