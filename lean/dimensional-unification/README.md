# Dimensional unification: the working package

> "[T]he measurable world is full of three-dimensional records, but all of them are produced by higher dimensional systems, and so
> no physics unification can take place in low-dimensional space because the joins between things are high-dimensional. That's all
> the thesis is."
>
> Ian Todd, 22 December 2026

The smallest form of this lives in its own repository,
[`todd866/dimensional-unification`](https://github.com/todd866/dimensional-unification): one theorem and what it assumes, and nothing
else. This package is where everything that hangs off it is kept and worked on. It was moved here on 23 December 2026, whole, so its
`Core/` and `Whole` are the longer versions that the rest was built on. It uses nothing but Mathlib, with no `sorry` and no custom axioms.
The assumptions that are left are listed below, and some of them carry a lot.

> **Start here:** [the thought experiments before 1950](docs/THOUGHT_EXPERIMENTS.md) · [the paper](PAPER.md) ·
> [plain-English field guide (PDF)](docs/Dimensional_Unification_Field_Guide.pdf), which covers the chapters too

| Part | What it is |
|---|---|
| [`Whole`](DimensionalUnification/Whole.lean) | The high-dimensional whole: one reversible evolution of all the prime modes |
| [`Thesis`](DimensionalUnification/Thesis.lean) | One record translates into another exactly when their join is no bigger |
| [`Core/`](DimensionalUnification/Core) | Record, heat, Einstein's equation, in one theorem |
| [`Hangs/`](DimensionalUnification/Hangs) | What derives an assumption of the core, or follows from it |
| [`QuantumSecondLaw`](DimensionalUnification/Hangs/QuantumSecondLaw.lean) | Unitary dephasing raises von Neumann entropy, recovers Shannon at `c = 0`, enforces Reeb-Wolf coherence heat floor, and gives `1 / τ` finite-time dissipation (closes Roadmap #4) |
| [`PageCurveFold`](DimensionalUnification/Hangs/PageCurveFold.lean) | Symmetric finite-horizon Page ceiling peaking at `N / 2`, Hawking thermal violation after Page time, and linear radiation-information recovery |
| [`ExternalFieldEffect`](DimensionalUnification/Hangs/ExternalFieldEffect.lean) | External field strictly suppresses the 2D-pinned boost, recovers Newtonian gravity as `g_ext → ∞`, and linearly discriminates hybrid mixtures |
| [`TransientDimensionAndPatches`](DimensionalUnification/Hangs/TransientDimensionAndPatches.lean) | `1 - 1 / D` exponent separation (`D = 2` vs `3`), off-prime detuning crossover `ε / δ`, nematic isotropy bounds, `S²` zero quadrupole, and hysteresis wake offsets |
| [`ShellLensingAndRelaxation`](DimensionalUnification/Hangs/ShellLensingAndRelaxation.lean) | BTFR slope-to-dimension inversion, cored axisymmetric `S²` shell profiles, `vc / r` orbital precession monotonicity, and two-component aperture mass ratio |
| [`RadialAccelerationAndSeam`](DimensionalUnification/Hangs/RadialAccelerationAndSeam.lean) | Screened RAR deep-2D floor and Newtonian recovery, linear-bulk core contamination theorem, and post-merger exponential relaxation decay |
| [`AnchorMetricGravitySeam`](DimensionalUnification/Hangs/AnchorMetricGravitySeam.lean) | Binds `S5` anchor ticks and `S10` area shifts to symmetric graph-Ricci entanglement deficits, plus `n² < n^(9/4) < n³` (closes Roadmap #3) |
| [`FieldCutAreaBound`](DimensionalUnification/Hangs/FieldCutAreaBound.lean) | Bosonic mode entropy monotonicity, boundary-cut area lower bound, KL positivity, vacuum least-room theorem under area caps, and Unruh modular bridge (advances Roadmap #1) |
| [`PrimeHolderRigidity`](DimensionalUnification/Hangs/PrimeHolderRigidity.lean) | Parseval purity uniqueness, uniform mixture `1/k ≤ 1/2` floor, `2 w_p w_q` split-holder gap, phase-torus rank strict drop, and disjoint pure-prime returns (advances Roadmap #2) |
| [`DimensionalGreenUniversality`](DimensionalUnification/Hangs/DimensionalGreenUniversality.lean) | 2D flat-rotation log potential, 3D `1/r` decay, 4D `1/r²` injectivity, Laplacian amplitude scale invariance, and stellar `M/L` acceleration monotonicity |
| [`ProgrammableMetaTime`](DimensionalUnification/Hangs/ProgrammableMetaTime.lean) | Bijective reversible gate composition, noncommutative hysteresis drive order, depth-independent Landauer commit cost, `2^n` branch capacity, and entangled anchor tick dilation |
| [`GoldilocksCascade`](DimensionalUnification/Hangs/GoldilocksCascade.lean) | Low-D compression deficit, unique Goldilocks V-curve minimum at `k = m`, 4-domain cascade product monotonicity, and exponential SA-bubble branch advantage |
| [`CosmologicalIngress`](DimensionalUnification/Hangs/CosmologicalIngress.lean) | Monotone `a_H(z)` horizon drift, BTFR `v_flat(z)` boost, multiplicative `2^k` living ingress leverage, crust unit trap, and metabolic budget ceiling |
| [`MultiVelocityBTFR`](DimensionalUnification/Hangs/MultiVelocityBTFR.lean) | Exact BTFR slope-to-dimension inversion (`β=4→D=2`, `β=3→D=3`), strict antitone ordering, Deming-orthogonal residual nonnegativity, and horizon intercept shift |
| [`ContinuumCutoffApproach`](DimensionalUnification/Hangs/ContinuumCutoffApproach.lean) | UV area divergence under cutoff refinement, exact counterterm cancellation in entropy differences, `I(A:B)`, and `D(ρ ‖ ρ_vac)` (advances Roadmap #1) |
| [`Chapters/`](Chapters) | Earlier results that the core does not use. Not part of the spine |
| [`domains/`](domains/README.md) | Science modules, built on the chapters |

---

## The Whole, and the Thesis as a Theorem About It

A record and the whole are **one thing**, not two. No high-dimensional layer sits behind the record and drives it. The record is the
whole itself, read at a few of its modes. [`Undivided.lean`](DimensionalUnification/Hangs/Undivided.lean) has one state and no second
system:

- **Nothing is left over.** The finite readings together are the whole, and nothing stands behind them (`undivided`).
- **No one reading is enough.** What it leaves open is as big as the whole (`open_part`).
- **A cut has one spectrum, seen from either side** (`both_sides_share`). So its entropy belongs to the cut, and neither side has it
  first.

A record is made when two modes of the whole interact by a controlled phase, and the whole changes with it. Neither mode is the control
([`Mutual.lean`](DimensionalUnification/Hangs/Mutual.lean), [`Making.lean`](DimensionalUnification/Hangs/Making.lean)):

- **Each records the other.** Exchange the two modes, and it is the same change of the same state (`both_symm`). Afterwards each
  shows what is read at the other (`each_shows`).
- **The view becomes the record.** Take modes that were made ready to hold a reading, and let them record the phases of other modes. The
  view of those other modes decoheres, and both sides have the weights of the record
  ([`Record`](DimensionalUnification/Hangs/Record.lean): `made`, `record_modes_hold`). Its entropy goes from `0` to `d log N`
  (`one_record`).
- **No record is free.** If a record shows anything, the whole is no longer what it was (`make_ne`). Yet nothing is lost
  (`norm_make`).
- **A record changes what comes next.** Take a later reading that leaves alone both the record and the way it was made. It has lost
  the interference between the record's alternatives, and nothing more (`next_reading`).
- **The orbit is infinite.** Start with the uniform state, which shows nothing at any mode, and let each mode interact with the next, for
  ever. Every record is new (`unending`), and no state comes twice (`unending_never_returns`). That is a before and an after with no
  clock, and only a whole with infinitely many dimensions has room for it (`History.infinite`).

A record is an alignment of phases, which the evolution below keeps but does not make
([`Record`](DimensionalUnification/Hangs/Record.lean)). If energy is never negative, the primes are the parts,
and then no record is perfect, only as near to it as we like
([`NonnegativeEnergy`](DimensionalUnification/Hangs/NonnegativeEnergy.lean)). So the statement about modes made ready is about a
limit that such a whole comes near and does not reach.

**When is there a record?** This asks for no act and no clock. It asks where in the one state there is a record, and one answer is: where
two modes are aligned ([`When.lean`](DimensionalUnification/Hangs/When.lean)). What the two carry together depends only on their phase
difference (`pair_energy`). In the part of the state where they carry enough for one bit, each holds the record of the other
(`each_holds_the_other`). The uniform state shows no entropy at a mode, because its parts interfere. That one part of it shows a record in
full (`record_in_part`). Alignment is enough, and not needed: any fixed phase difference gives a record (`any_phase_difference`). So the
energy does not yet do the work that it should. It neither makes the record nor limits what it shows, and here no energy passes. Why we
meet that part of the state, and not the rest, is not shown.

Which modes interact in `Mutual`, and when, is put in by hand, and so is quantum mechanics itself. The change is not yet the evolution of
the whole described next, which is fixed, and in which no record has a part. The state keeps every alternative, and nothing here says why
we meet one of them.

In [`Whole.lean`](DimensionalUnification/Whole.lean) the whole is one reversible evolution of infinitely many oscillators, one for each
prime. It never repeats, and it has no clock, position or metric. A record sees a few of its modes, each to some resolution of `N` steps
to a turn. [`WholeJoin.lean`](DimensionalUnification/Hangs/WholeJoin.lean) proves the thesis for it:

- **Records do not translate.** Two records that see different modes meet every pair of readings, at arbitrarily large `t` (`every_pair`).
  So no rule gives one from the other (`never_translates`).
- **The join is bigger than the records.** Whatever produces two three-dimensional records of different modes has at least `N⁶`
  states (`two_records_need_six`).
- **Nothing finite stands in for the whole.** For every finite system there is a finite record of the whole that it cannot
  reproduce (`no_finite_stand_in`).

[`Thesis.lean`](DimensionalUnification/Thesis.lean) has the exact statement for any system with finitely many states. The *join* of
two records is the set of pairs of readings that occur together, and one record translates into another exactly when the join is no
bigger than the record (`translates_iff_join_card`).

A number of states is not a dimension: one line has room for any number of points, if they may lie as close together as we like.
[`Dimension`](DimensionalUnification/Hangs/Dimension.lean) says it of dimension itself, and counts nothing. Let each phase be **read**
from whatever carries the modes, so that a small change of the carrier is a small change of phase. And let the carrier be compact, so
that states which come ever closer together close in on a state.

- **The whole has no finite dimension.** Nothing of that kind with finitely many dimensions carries it
  (`whole_has_no_finite_dimension`). The bare line of time does, but it is not compact: the evolution comes back as near as we like to
  where it was, and the line does not (`line_carries`).
- **Dimensions add for independent records.** What carries two records of three primes each, all different, has at least six
  dimensions (`prime_records_need_six`).
- **A line has a closure of many dimensions.** The orbit of `m` modes is a line, and its closure has dimension `m`
  (`evolution_is_a_line`, `dimH_closure_evolution`).

These are dimensions of the whole's states, not directions in space.

**Where the third dimension of space is pinned, time stops ticking** ([`Pinned`](DimensionalUnification/Hangs/Pinned.lean)). Take a round
mass with nothing around it, as Schwarzschild found it. Go a small length outward, and the sphere grows by that length times the rate at
which a clock held there ticks (`opens_at_the_rate`). With no mass, space opens fully and every clock ticks alike (`no_mass`). At the
horizon both stop, and the area is still there (`pinned`). The clock there no longer distinguishes one `t` of the whole's evolution from
another. Outside, one reading of it leaves a line. At the horizon it leaves the whole, which no finite number of dimensions bounds
(`opens_out`), and near the horizon it leaves nearly that (`nearly_the_whole`). Schwarzschild's solution is taken here, and so is the join
between `t` and a clock far away. Why mass pins that dimension is not shown.

**Why do programs gather?** They run on excited modes, so they have energy, and energy slows the clocks near it. Outward, the rate of
clocks grows by `m / R²` for each unit of length (`rate_gradient`): Newton's law, exactly. So the phase of a wave gets a gradient, of its
energy times that (`phase_gradient`), and a phase gradient is momentum. It falls, and all fall alike. **It is the rule by which light is
refracted into glass**: a wave bends toward where it runs slower. For light the stretching of lengths counts as much as the slowing of
clocks, and one formula goes from a slow fall to light (`refraction`), with the deflection angle `4m / b` for light that passes at `b`
(`deflection`). To keep it from falling takes locks, for as long as it is held (`cost_against_falling`). To stay together, what fell has
to leave its energy somewhere: in others that fly off, or in the modes, by locks. Given a coupling, a lock makes itself as far as its cost
matches what the fall gives (`goes_over` in [`CoupledOscillators`](DimensionalUnification/Hangs/CoupledOscillators.lean)). The more modes two
things have, the more relations there are to match it. **In the [runs](../../analysis/hysteresis_programs/README.md), things of one mode
gather no more than things that cannot lock, and things of many modes stay together.**

The core below can start from the whole and lose nothing. In [`WholeRecord.lean`](DimensionalUnification/Hangs/WholeRecord.lean) a
state of the whole is an amplitude over all the modes at once, and every crossing of the core is a reading of one
(`crossing_from_whole`). The uniform state favours no reading, so a record of `d` modes holds `d log N`, whichever modes they
are, and records of different modes add (`uniform_entropy`, `uniform_entropy_add`).

That the records of physics see different modes of such a whole is the claim, and is not proved here. Nor is it shown which state
the whole is in at a horizon. Which modes a horizon couples to is in `HorizonCoupling`.

---

## The Core, and What Hangs Off It

The core is one theorem, in which each step is about what the step before it defines. It is three files
([`Core/`](DimensionalUnification/Core): `Heat`, `Horizon`, `Chain`) and imports nothing but Mathlib:

1. **Quantum → record.** A reversible copy leaves a diagonal record with the Born weights (`record_is_diagonal`).
2. **Record → heat.** Clearing that record costs at least `kT` times its entropy. Anything paid beyond that is *waste*.
3. **Heat → geometry.** If horizon area counts what crossings register, and the heat through a horizon is the heat of clearing it,
   then **no crossing wastes heat exactly when Einstein's equation holds** (`einstein_iff_nothing_wasted`).

### From prime modes to Einstein's equation

The core takes much of its physics as given. The strongest form so far derives most of that, and starts from prime modes. It is one
theorem, [`Together.Premises.einstein_of_primes`](DimensionalUnification/Hangs/Together.lean), and all that it assumes is in the
second table below:

> Take a registration whose holders are prime modes in one exact phase. It has two holders and three indices. Let its record have
> one direction for each index, be synchronised, and write every phase that its counts pass through. Then the record holds `n^(9/4)`
> registrations, and a metric that it reads has one direction of time and three of space. Now take
> the whole as one wave, and a horizon as a cut of it: one side is seen and the other is not. The most entropy that a view can have is
> `η` times the area of the cut. At every horizon the vacuum leaves the least room under that limit, against a wave that brings the
> energy that crosses, **exactly when** the metric's own curvature obeys Einstein's equation, with one `Λ` and `G = 1/(4ħη)`.

No premise names three, four or `9/4`. The number put in is two: each index passes between two parties. Without the prime modes, the
theorem holds for a record with any number `m ≥ 2` of directions, which then holds `n^(m²/(m+1))` registrations (`Premises.einstein`).
Synchronisation is used for that number only. The part about gravity holds for any record (`Gravity.einstein`).

**Spacetime is not a record.** Nothing is registered at the horizon here, and area is a limit, not a tally
([`Cut`](DimensionalUnification/Hangs/Cut.lean)). The whole wave has no heat and no clock. Those belong to a view of one side of it, whose
entropy changes by energy over temperature, to first order (`Change.first_law`). The limit need not be reached. If a small change of the
wave, in either direction, never leaves less room under it than the vacuum does, then the balance is exact, because a least value has no
slope (`balance_of_least_room`). There can be room to spare throughout (`exists_unreached`). A limit on changes in one direction gives
only one side of the equation.

The core tells the same step for a measurer who does keep a record. There each crossing is a limit of finite exchanges whose waste
goes to zero ([`FirstLaw`](DimensionalUnification/Hangs/FirstLaw.lean), `Gravity.reversible`).

![The chain from one wave to Einstein's equation, with what is proved below it and what is still assumed above it](docs/figures/record_to_einstein.png)

The premises hold together. In [`Expanding`](DimensionalUnification/Hangs/Expanding.lean), the record of a registration between the
prime modes 2 and 3 reads a curved, expanding universe with matter everywhere. Einstein's equation holds in it, and heat crosses
every horizon (`primes_hold`). Any record with two or more directions reads such a universe, synchronised or not (`gravity_holds`).

| The core assumes | Now derived in | From |
|---|---|---|
| The second law, and that a record can be cleared with as little waste as we like | `SecondLaw`, `QuasiStatic` | a reversible step on the record and a finite bath, which starts in its thermal state and uncorrelated with the record |
| That a crossing wastes nothing, which is the core's condition for Einstein's equation | `Cut`, `FirstLaw`, to first order | a view in its thermal state, of which the crossing is a small change |
| That a horizon is in its thermal state | `Cut` (`gibbs_of_thermal`) | thermal correlations of what is seen, for finitely many levels |
| Light is focused by curvature; the Bianchi identity | `Focusing`, `Curvature` | any smooth metric |
| Energy is conserved | `Matter` | the wave equation of the matter |
| The temperature of a horizon | `Unruh` | correlations that are an analytic function of the interval alone and have no bound towards the light cone |
| Heat and area carry the same small factor | `AreaCount`, `Together` | the boost and the expansion both vanish at the crossing |
| Three dimensions of space and one of time | `PrimePairs`, `RecordCone`, `Together` | a registration between prime modes in one exact phase, a record with one direction for each of its indices, and an interval for which a full turn of that record is light-like |

**These inputs are still assumed.** They are not all of one kind. An infinite whole has room for any world, so they will not all follow from it.
What can be asked is whether a world with Einstein's equation, or with light, could do without them ([`Required`](DimensionalUnification/Hangs/Required.lean)).
**Needed**: it could not, given what the row says. **Free**: another choice would do as well. What is marked *assumed* is not sorted yet, and
sorting or removing it is the most valuable thing that can be added.

| Input | Where | Status |
|---|---|---|
| The energy that crosses a horizon is the energy that the view gains. That is the energy that the boost measures (`energy_through`) | `Cut.Holds`; in the core, `Registers.heat_eq` | **Needed** exactly when the next row holds: with Einstein's equation the two stand or fall together (`any_two_give_the_third`). It may be any fixed multiple of it, the same at every horizon: that only rescales `G` (`einstein_iff_proportional`). The view may have infinitely many levels, if the thermal state exists and the entropy has a slope at the vacuum (`InfiniteView`). It is tied to the vacuum below by its temperature only |
| The vacuum leaves the least room under the limit on what a view can hold | `Cut.Holds`; in the core, `Registers.area_counts` | **Needed** exactly when the row above holds, but only that the room left has no slope at the vacuum (`stationary_iff`). The core has a record in its place, whose entropy area counts. In the core it can be put without mentioning area: what a crossing registers is read from the curvature by one linear rule, the same for every observer (`OneRule`). The two are equally strong. It need only hold up to a vanishing share of the area (`WholeCells`). It does not follow from the other rows (`FixedBackground`) |
| Something couples the two sides of a horizon | the change of the wave in `Cut.Holds` | **Needed**, given the first row and Einstein's equation: with nothing coupled, no energy crosses any horizon and no area changes (`uncoupled_is_empty`). Why anything couples is not shown. Which coupling is **free**: the equation sees only the energy it brings (`Cut.holds_iff`) |
| The record reads one smooth field as its interval. The light cone does not distinguish a phase from its reverse, and a full turn is light-like | `ReadBy` in `Together`, `RecordCone.RecordInterval` | assumed. Together these ask **exactly** for a smooth metric with one direction of time and as many of space as the record has directions (`readBy_iff`). What the record gives is that number. **Needed** for light in each direction: a sign opposite to that of the count (`light_iff`). That the light-like displacement is a full turn is a choice of units, so **free** (`exists_extent_iff`). Quadratic is the same as smooth at no displacement (`RecordInterval.of_scaling`), and what the record registers is already blind to the reversal (`registers_reverse`) |
| Registrations synchronise: a registration's own count separates each direction, without winding | `S6b.SyncRecord.sync` | **Free** for gravity: a record reads a curved universe with or without it (`Expanding.gravity_holds`). Needed for a tick to be the unit of the interval in every direction (`RecordInterval.minkowski_iff`), and assumed for `n^(9/4)` |
| Matter is a scalar field that obeys a wave equation, with any smooth potential | `ScalarField` in `Matter` | **Free**, except that energy is conserved, which is assumed: any conserved energy will do (`Together.einstein_iff`) |
| The limit adds over the parts of a horizon, is finite on bounded parts and is not zero. No place on a horizon is special, and the limit is one for all horizons | `Capacity` in `AreaCount` | assumed; then it is `η` × area, with one `η`, whose size is **free**, and so is the strength of gravity. Given the first two rows, Einstein's equation fixes only the temperature times the change of the limit: it is `κ δA / 8πG`, with no `ħ` (`temperature_times_cap`). So going by area at a crossing is **needed** once the temperature is the horizon's (`area_and_temperature`). The second sentence can be traded for this: the limit is a measure on the states of the whole that is invariant under its evolution, the directions of a horizon are read through distinct modes, and all their records have the same count in a full turn (`AreaFromEvolution`). That is as strong in effect, but it is asked of one line and not of every direction |
| A vacuum's correlations near a horizon are a function of the interval alone, analytic except at time-like separation, and grow without bound towards the light cone. The bath is at a temperature at which they are thermal along the boost, in the sense of the KMS condition | `IsVacuum`, `IsThermal` in `Unruh` | assumed; nothing is asked about the field, its mass or the dimension. The temperature it leads to is **needed** once the limit goes by area, wherever something crosses (`area_and_temperature`) |
| Every phase that a registration's own count passes through is written | `S6b.SeparationsShared` | the whole supplies the combinations: one reversible evolution of all the prime modes, read through distinct primes, visits every combination of windows at arbitrarily large `t`, at one `t` for the whole record (`Whole.visits_after`, Kronecker density from the independence of the `log p`), so the visited set shares its separations (`BeatTicks.whole_supplies`). One registration's own beats cannot: read at one `t`, they are locked (`BeatTicks.triangle_not_shared`). A visit registers when `N` modes of the whole outside the record carry at least `E` in their collective mode (premise 20, `Alignment.Registers`); the whole aligns any `N` of them at a visit to every combination, at arbitrarily large `t`, so `BeatTicks.VisitRegisters` holds once `E < N` (`Alignment.visitRegisters`). `E = kT(1 + ln 2)` with `kT = 1` the whole's own mean over a bath of other modes, so `N ≥ 2` (`Alignment.enough_eq`, `Alignment.two_le`); named: the bath's mean as `kT` and the excess over it as what transfers |
| A registration writes one record; each index of the job is passed between two of the parties, and no two indices between the same two; the record reads each index at some resolution, in full exactly when the index is passed to it; it reads each holder, and merges | `PrimePairs.PrimeRegistration` | assumed |
| Each holder is one prime mode, a different one for each, and the holders share one exact phase at some `t ≠ 0` | `PrimeRegistration.mode`, `.aligned` | assumed; no three primes ever can (`no_triple_aligns`), so with the row above there are **two** holders and **three** indices. The single `t` matters: if each pair of holders may meet at its own `t`, three holders fit (`own_t_three`) |
| *Reading:* a registration is one event that its holders share, and the record then compares itself with each holder separately, at that holder's own moment | `PrimeMixtures` | assumed, a reading of two of the programme's premises. It is why the holders share a single `t` above. Three holders that meet only in pairs need three moments (`pairwise_needs_distinct_events`); that this makes three registrations is the reading, not the theorem |
| `S6b`'s readout and that record are two readings of the same job: they merge the same histories, and the readout has one direction for each index | hypothesis `same` of `einstein_of_primes` | assumed; then the count is `n^(9/4)`, and the record reads two indices in full and the third at `n^(1/4)` |
| *Instead of the prime modes:* the count of registrations is `n^(9/4)`, and the record has one time count | hypotheses of `EfficientRecord.shape` | assumed; then two holders, three indices and three directions follow |

`Premises` also fixes what can always be had: `n > 1`, a primitive root of unity to label the phases of each direction, and two scales,
`ħ` and the strength `κ` of each boost. Any positive scales will do.

The rows named `S6b` belong to [`IsotropyFromSync`](DimensionalUnification/Hangs/IsotropyFromSync.lean), which gives `9/4` from three
directions without a clock, a metric or a position. `ThreeSlots.witness` shows that its assumptions hold together at every scale `n = s⁴`.

**Rule.** The core never imports what hangs off it. A result may hang if it derives one of the inputs above or follows from the
theorem. So far, in [`Hangs/`](DimensionalUnification/Hangs):

- `IsotropyFromSync`: a synchronised record that writes every phase its counts pass through writes every combination of phases. So a
  job with three indices has `n^(9/4)` registrations.
- `RecordCone`: the horizon's light cone comes from the record. Take an interval that sees no more than the record does, and for which a
  full turn is light-like. It has one time direction and one space direction for each phase direction (`interval_eq`), and in ticks it is
  Minkowski's **exactly when the record is synchronised** (`minkowski_iff`). With three or more directions, the area of a patch is then
  the number of its phase combinations, again exactly when it is synchronised (`area_counts_iff`).
- `AreaFromEvolution`: area is the occupation measure of the whole's evolution. Read the directions of a record through distinct modes.
  Then the area of a patch, by the record's own interval, is the fraction of the whole's orbit that is spent on it, times the square of
  the count in a full turn (`area_eq_occupation`). Nothing is counted, and no synchronisation is asked. The interval is taken, and the
  evolution agrees with it. And if the limit on a horizon is a measure on the states of the whole that is invariant under its evolution,
  then no place is special, in any direction: this is unique ergodicity (`invariant_eq_haar`). There is one strength for every horizon
  whose record has the same count (`invariant_area`), and it serves in the main theorem (`einstein_of_invariant`). Through one mode read
  twice, both fail (`one_mode_is_not_enough`, `one_mode_not_uniquely_ergodic`). That a horizon's directions are read through distinct
  modes is assumed, and so is that the vacuum leaves the least room under the limit.
- `Conflict`: **folding conflict, curvature and hysteresis are one thing.** Places have states, and between them there are wants.
  All of them can be met exactly when what is carried from place to place does not depend on the way (`meets_iff`). For a folding chain
  that is having no conflict, and for spacetime it is being flat. Three folds that each want to differ, and an eighth of a sphere, fail
  by the same theorem. Keep with each place what was carried there, and that larger whole has no conflict (`whole_has_none`). There is
  one below exactly when some loop brings the view back and not the whole (`conflict_iff_loop`). A want that cannot be met is given up,
  or needs something new (`go_up_iff`).
- `GoodQuantumNumber`: **two parts have labels of their own only while they are uncoupled. The joint one stays exact.** What one part
  gains the other loses, so both labels are conserved or neither is (`both_or_neither`). A state that is alone in its joint value stays
  pure at any coupling (`pure_of_alone`). Two that share one are mixed by any coupling at all, with no threshold (`label_exact_iff`),
  and only a little while it is weak (`minority_le`). The example is the bond of carbon with bismuth, measured in 2026: one pure pi pair
  and two mixed pairs, as the joint value alone requires or allows. All of the physics is known.
- `StandIn`: **what a machine needs to stand in for a wave with couplings of high order.** It counts what a machine has to write down,
  and puts no number on the whole. A coupling turns the sign where all of its modes are up together. Each can be undone, and none shows
  in which modes are up (`shows_nothing`). A machine that is ready for every pair of settings needs one bit for each coupling (`need`,
  `enough`): `n` for independent modes, about `n ^ 2 / 2` in pairs, and `2 ^ n - 1` for every order (`card_all`). Each mode that is read
  halves that (`read_mode`). Relations that join many modes by adding, as those of `Hysteresis` do, are cheap (`turns_single`). What
  crosses a cut belongs to neither side (`split_iff`). What is stored was put in, one move for each coupling (`moves_ge`).
- `Required`: **what a world like ours has to have.** It asks which inputs a feature of our world needs, and does not derive them. Take
  three statements: a view gains what crosses its horizon, the room left has no slope at the vacuum, and Einstein's equation holds. Any
  two give the third. With nothing coupled across horizons there is no gravity at all, since an uncoupled change leaves the entropy of
  every view as it was (`entropy_apart`).
- `Settings`: **what changes when a setting changes.** Make `G` larger and all energy smaller by the same factor, and Einstein's
  equation sees no change (`einstein_rescaled`). Quantum mechanics does: `α = G m² / ħc` is smaller (`strength_rescaled`), and keeping
  both leaves nothing to turn (`both_keep_iff`). A stronger coupling is always favoured only if coupling costs nothing
  (`stronger_favoured`); see `PartlyLocked`. Cold matter stands only if it has
  fewer than `α^(-3/2)` bodies (`stands_iff_count`), and at `α = 1` nothing does (`nothing_stands`). Both the least and the most that a
  star can have go by `α^(-3/2)`, so the strength of gravity decides how large stars are and not whether there are any, while `α` is far below one (`same_stars`). In
  four dimensions of space or more, any gravity at all leaves the energy with no lowest value (`no_floor`). Outside a mass `m` something
  can be held still exactly when `9 Λ m² < 1` (`still_iff`). All of the physics is known. Taken: Newton's gravity, with factors of order
  one dropped. Not shown: that the three constants which stand for the strength of gravity in this package are one setting.
- `SameExponent`: **where turbulence's 9/4 and the record's meet.** With the flux `u ^ m / ℓ` at every scale and the cascade stopped where a scale's
  Reynolds number is one, a flow has `Re ^ (d m / (m + 1))` modes in `d` directions (`scale_ratio`, `modes`). The record's exponent is
  `m d / (d + 1)`. The two are equal exactly when `m = d` (`same_iff`), and on `m = d` they are `9/4` exactly when `m = 3`
  (`nine_fourths_iff`). So one premise gives both only with `m = d` and one `3` put in. The `+ 1` is friction in the one and time in the
  other, and the two `3`s change places. Matching either with `ω` also needs a dictionary between `n` and `Re`, which is put in. Not shown: why the order of
  the interaction is the number of directions.
- `PartlyLocked`: **what is favoured is to be partly locked.** `Favoured` lets coupling cost nothing. Here a mode that locks to the common
  mode gives up entropy `s`. Then the share that locks is never all and never none (`favoured_partly`), and it is at most
  `exp (1 + L - s)`, with `L` the most that locking pays (`favoured_weak`). So with the coupling held, the more ways the modes have to
  move, the weaker the common mode, and it is never gone (`favoured_to_zero`). Taken: that what locking pays has a bounded slope. For
  many bodies in one place under gravity it does not, and that is collapse. Not shown: what `s` is in the whole.
- `InfiniteView`: **the first law for a view with infinitely many levels.** `Cut` has finitely many, and a field does not. The entropy of
  a state of finite energy and entropy, with any interference between levels, is the energy over the temperature plus a constant, less a
  shortfall that is never negative (`entropy_eq`). It is least at the vacuum, so to first order there is none (`first_law`). The levels
  `log n` of the whole give an example at every energy (`exists_change`). So the vacuum leaves the least room at every horizon exactly
  when Einstein's equation holds, for such views too (`einstein_iff_infinite`). Taken: that the thermal state exists, which it does not
  for a field right up to its horizon, and that the entropy has a slope at the vacuum.
- `Undivided`: the record and the whole as one state. See the top of this page.
- `CommonMode`: **the infinite whole is lonely, and a common mode is what links states.** A state here is one of the entire whole. The
  overlap of any one with the whole's orthonormal levels goes to zero (`whole_is_lonely`). What overlaps with many states makes some of
  them overlap with each other, so it is a common mode (`overlap_of_common`). Endlessly many states that stay distinct can each have only
  a small weight in one mode (`common_is_weak`). For states with only one common mode the overlap squared is the product of their weights
  (`overlapSq_eq_product`), and the whole has room for any weights (`any_weights`). Read the common mode as spacetime and the weight as
  mass, and that is the form of the product of the masses in Newton's law. This is a reading, and there is no energy in it. The whole's
  own evolution never changes the overlap of two states (`evolution_preserves_overlap`). So a link that forms and holds has to be looked
  for between subsystems of one state, and that is not shown.
- `Hysteresis`: **programs of many and changing dimensions, on a whole where every step can be undone.** A lock is a phase lock made by a
  reversible exchange: a relation between any number of modes takes the phase of a mode not used before, which then stores the old value
  (`holds`). It is an involution (`act_act`). A program is a stack of locks, all in force at once (`all_held`). Its dimension is the
  number of modes in play less that of the relations locked, so each lock takes one off and each release gives one back (`dimension_eq`),
  and every dimension can be had (`any_dimension`). Two states can look alike in every mode but the one that stores the past, and look
  different on release (`hysteresis`). Let the whole evolve before the release and the loop does not close (`loop_opens`). With a fresh
  mode each time, a relation is locked against any perturbation (`held_through`). A used mode brings the old value back
  (`reused_mode_fails`). With controlled locks, one fixed law computes every Boolean function of `n` readings, and the state of the fresh
  modes says which (`universal_law`). Relations that want values that do not go together are like the folds of a protein in conflict: the fewest to
  let go are the fewest that need a new mode (`let_go_or_go_up`), and with a new mode for each any pattern can be had (`never_stuck`). A pattern
  that can be had is never more than half a turn away, all modes turning at once, however many patterns there are (`half_a_turn`), and **the whole's own
  evolution brings the relations as near it as we like, from any state and after any time** (`flow_turns`): nothing steers them, and a lock then makes one
  value exact, which is a value some unread mode was already holding. **The patterns are had by not reading them**: `d` modes read to `L` windows each carry `∏ L` patterns and the
  evolution passes through every one of them writing nothing (`patterns_card`, `Whole.visits_after`), while holding `k` relations costs `k` modes
  (`dimension_eq`) and filling them costs the logarithm of their product (`load_cost`). So the modes still unread are the whole capacity to solve, and an
  exponent such as `9/4` is paid in energy and in modes rather than in steps of a clock. That locks happen, and that fresh modes stand ready, is taken: readiness has a price
  (`no_free_lock`). The evolution carries every relation off in the end (`not_for_good`), and what it costs to keep one is set by its
  frequency. **With modes below a given frequency, it is relations between many of them that last**: a pair of primes up to `N` drifts by
  at least `1 / N` (`drift_lower_bound`), and all `n` of those primes have a relation with a frequency of at most the sum of theirs over
  `2 ^ n - 1` (`slow_lock`). With enough modes one lock lasts for as long as you like (`as_long_as_you_like`). Each lock uses up a fresh
  mode, which is a record, so what lasts is set by how much record there is to spend (`budget`). For a set energy Newton's constant is not
  in that. It says how much area goes with the records (`same_record`). **What a lock costs in energy follows from the lock itself**
  (`cost`): it is free exactly when the fresh mode and the mode that is moved have equal occupation numbers (`free_iff`), and an empty
  fresh mode is paid for at its own frequency, `log r`, less that of the relation (`cost_empty`). So slow fresh modes are cheap, and they
  run out. Where energy is never negative, a lock on several modes is possible only for waves whose modes have quanta enough
  (`always_possible_iff_swap`, `possible`). It is only a matter of energy: put more quanta in the modes of the lock, and the share of the
  state for which it fails goes to zero (`nearly_possible`). How much record a fresh mode takes is put in. Which programs form by
  themselves is not shown.
- `Program`: **loops inside loops run one way for a view, and are undone in the whole.** One closed loop, seen through its prime parts, acts
  on itself and makes records, and a full turn takes them back (`loop_records`, `loop_closes`). Nested loops can be wound back together
  (`wind`), and a view of any one of them cannot (`view_cannot_unwind`), though nothing is lost (`remembers`). Wind, move on, and wind back,
  and the loop does not close (`loop_stays_open`). That the loops are nested and wind is taken. That records and direction come from one
  motion is not shown, and neither is a map between nested loops and the prime modes.
- `Finished`: **what it takes to finish a measurement.** Takens' question, asked of the whole. One observable that every mode affects
  distinguishes every two states, over the entire evolution (`one_observable`), and no finite number of samples does
  (`finite_samples_fail`). With a bounded energy every record falls short by at least a fixed amount (`short_by`). Nothing here is about
  horizons. The reading we now take is that what goes past one returns to the whole, and no record of it is made.
- `ModeSaturation`: **a few modes saturate, and the rest goes to all the others.** Near the fold of the prime modes, any finite group of
  modes can have only so much energy, while the whole has no limit. So the fraction in that group goes to zero. Not shown: which modes
  make space and time, or that this is what happens at a horizon.
- `Jammed`: **gravity from jamming.** Take a horizon to be where the phase of all that has gone in just matches what its area can take. It
  stays matched exactly when Einstein's equation holds (`einstein_iff_stays_matched`). No record, entropy or second law is used. Not
  shown: that space and time lose the lead there, or the size of the room to each unit of area.
- `Light`: **light, clocks and horizons.** A wave's clock is its own quantum phase, and its rate is `m / E` (`phase_along`). Light has
  none. Waves of light together have one unless they all go the same way (`lights_no_clock_iff`). A horizon is light all going one way,
  and Einstein's equation holds exactly when its area changes with what the crossing waves gain in `m²` against that light
  (`einstein_iff_gain`). Not shown: that space and time are one form of oscillation of the whole, or what these waves are in the prime
  modes.
- `Translate`: **the layer between the whole and a view of it.** A program that picks each move by what it finds, and writes the choice
  down, loses nothing and never returns (`loses_nothing`, `never_returns`). The choice need not be written exactly when it can be read
  back from the result (`free_iff`). Not shown: that space and time are such a view, or a join to Einstein's equation.
- `Generate`: **how a reversible substrate makes its own layer.** Two parts of it move by each other in turn. The past is kept in its
  deeper loops (`kept_inside`), one law carries out any sequence of moves (`programmable`), and the view has autonomous dynamics that
  cannot be undone (`view_autonomous_law`, `view_irreversible`). Two states can show the same and go on differently, by what they went
  through (`hysteresis`). Not shown: that space and time are such a view.
- `LineProgram`: **the same on the whole's own modes.** `Generate`'s loops are phase-locked to each other, so they are one degree of
  freedom. Here a line of prime modes is shifted, one mode at a time, and the rest of the whole is the body. The past is kept in the line
  (`kept_inside`), one law carries out any endless sequence of moves (`programmable`), and what comes into view is not settled by what is
  seen (`not_in_view`). With finitely many modes the line is periodic (`finite_cannot`). What makes the line shift is taken up in
  `EigenstateMaps`.
- `AutonomousView`: **when a view has autonomous dynamics.** Exactly when what has left it never comes back (`autonomous_iff`). Then the
  backwards dynamics is autonomous too (`backwards`), and the norm it loses is the norm of what leaves it (`norm_loss_eq_outflow`). A view
  whose waves are recurrent loses nothing (`recurrent_not_dissipative`), so irreversible dynamics needs an infinite-dimensional whole
  (`finite_dim_not_dissipative`). Under the whole's own evolution, which rotates each mode by itself, every normalisable wave is
  recurrent, so no view of such waves gets irreversible dynamics from it (`evolution_not_dissipative`). A record that goes on for ever, as
  in `HorizonDecoherence`, is the other case: its low frequencies have infinite weight, which no normalisable wave has.
- `LineShift`: **a view with irreversible dynamics.** A line of prime modes is shifted. The modes off the line may be moved too, but not
  by the modes that have passed (`ShiftsLine`). The view is all the waves that do not depend on the modes that have passed. It has
  autonomous dynamics (`view_autonomous`). A quantum still to come is seen until it passes the mode in view (`seen_coming`), and then
  never again (`seen_passed`). Backwards nothing leaves the view (`backwards_invariant`). So one change of the whole, which can be undone,
  gives a view that loses norm one way and keeps it the other way. This is the same when the modes off the line are left alone
  (`lineShift`), so that no record is made anywhere, and when record modes are used at every step (`recordShift`). A quantum that a record
  mode held is then lost (`recordShift_lost`), and each record is kept for one step (`recordShift_kept_one_step`, `recordShift_twice`).
  The recording step needs winding numbers of either sign. What makes the line shift is taken up in `EigenstateMaps`. Not shown: the same
  for a change that is not additive.
- `RecordShift`: **what the view keeps.** A second line of prime modes, the record modes. Each mode is recorded in a record mode of its
  own as it comes into view, and then both lines are shifted (`freshRecordShift`): a collision model. The view still has its irreversible
  dynamics (`shiftsLine_freshRecordShift`). One quantum of a mode together with its record mode is seen for good (`pair_seen`): when the
  mode passes it is one quantum of the record mode (`evolved_pair_zero`), which then moves on along the line of record modes
  (`pair_in_record`). A quantum of the mode by itself is lost (`mode_lost`), and so is one that the record mode held by itself before it
  was used (`alone_lost`). What the two hold together is kept. The recording step needs winding numbers of either sign. The prime modes
  have two such lines (`two_lines`). Not shown: what makes the record.
- `EigenstateMaps`: **where the shift comes from.** Take any invertible change of the whole's states that maps each energy eigenstate to
  an eigenstate, both ways. It can only permute the prime modes and phase-shift each by a fixed amount (`permutes_modes`,
  `mapsEigenstates_iff`). It gives some view irreversible dynamics exactly when some mode has an infinite orbit
  (`irreversible_change_iff`), and then the modes of that orbit make a line that is shifted (`shiftsLine_permuteModes`). So the shift is
  no longer taken for such a change. All this holds with energy never negative (`irreversible_forward_iff`). In the same way no mode is
  phase-shifted by the phase of another, and the only locks of `Hysteresis` that map eigenstates to eigenstates are transpositions
  (`lock_mapsEigenstates_iff`). Locks on relations need winding numbers of either sign. Not shown: which modes have infinite orbits, and
  the same for a step that takes a level to a superposition of several, such as a displacement (`PrimeOscillator`).
- `EnergyChange`: **irreversible dynamics of a view does not conserve energy.** A continuous change of the states that conserves energy
  only phase-shifts each mode by a fixed amount (`commutes_is_phaseShift`), and then nothing leaves a view that has autonomous dynamics.
  So a change that gives irreversible dynamics changes energies (`irreversible_not_energy_conserving`). At each step of a line the quantum
  that is shifted has a different energy (`step_changes_energy`), and along the line the energy has no bound, both ways
  (`line_unbounded`). Not shown: where the energy comes from, and how little will do.
- `When`: where in the one state there is a record. See the top of this page.
- `Making`, `Mutual`: each of two modes records the other. See the top of this page. `WholeMaking` puts
  `Making` in the terms of the prime modes.
- `Dimension`: how many dimensions the whole has, with nothing counted. See the thesis above.
- `Cut`: a horizon as a cut of a wave, with nothing registered. The unseen side has infinitely many dimensions, and only the view is
  finite. The proofs do not use how many. `WholeCut` below takes the wave from the prime modes. It replaces "area counts what is
  registered" by a limit that need not be reached. As an input this is weaker in form and as strong in effect (`holds_iff`). It is
  Jacobson's maximal vacuum entanglement (2015), put for a limit. `RecordCone` above, and `OneRule` and `WholeCells` below, are about the
  core's version, with a record.
- `FixedBackground`: what the premise "spacetime is read from the whole" does. Without it the geometry is a stage. Every view can still
  be thermal, take in the energy that crosses, and stay under `η × area`, but there is no gravity (`limit_without_gravity`). On one
  geometry the vacuum can leave the least room for one amount of matter only (`one_matter`). With the premise, `WholeReadings` below
  gets gravity.
- `Levels`: the entropy bound on a view, worked out from the prime modes. The level `n` is a wave whose winding number on each prime's
  circle is the power of that prime in `n`. The whole's own evolution multiplies it by a phase at the frequency `log n`, so that is its
  energy (`level_flow`), and different levels are orthogonal (`level_orthonormal`). So with energy at most `E` the whole has `e^E` levels.
  No reduced state on them has more entropy than their number allows, also when they interfere (`entropy_le_most`), some wave reaches that
  (`most_reached`), and it is the energy (`most_log`). That adds, and never falls when the energy grows, which `WholeReadings` below takes
  as given. It needs the infinite whole (`finite_part_holds_none`). Taken: winding numbers are never negative.
- `Record`: what a record is, how it is made and why it lasts. A record is an alignment of phases: the rest of the whole distinguishes the
  readings (`Distinguishes`). Then the reduced state has no coherences left and is the record (`record`), and with the weight `ε` out of
  alignment it is within `2 √ε` of it (`view_near`). A controlled phase shift makes one from ready record modes (`made`), and entropy goes
  from `0` to `d log N` (`one_record`). The whole's own evolution keeps every alignment (`evolution_keeps`) and makes none
  (`evolution_makes_none`). While one record mode is left alone, no change to the other modes undoes it (`lasts`), and with energy `E` one
  can act only on the primes up to `e^E` (`lasts_beyond`). Not shown: what makes the controlled shift, or that a given record comes to be
  held out of reach.
- `NonnegativeEnergy`: what follows when energy is never negative. The primes are the subsystems and `p q` is not one
  (`parts_are_primes`). No record is perfect (`not_perfect_record`), because lowest energies add and so two states never multiply to zero
  (`no_zero_product`). But for every `δ > 0` some state has a reduced state within `δ` of a full record, with entropy within `δ` of `d log
  N` (`forward_record`). So the exact statements of `Record` are about a limit. Taken: winding numbers are never negative. Not shown: what
  a given accuracy costs in energy.
- `Temperature`: the whole has one temperature at which it can hold any amount, its own (`own_temperature`), and there it holds its energy
  as entropy (`holds_its_energy`). Finitely many primes have none (`finite_part_any_heat`). A horizon takes in any amount and its
  temperature does not change, so its temperature is the whole's (`anySize_iff`). Then `η × area` is the most the whole can hold, at
  every horizon, exactly when Einstein's equation holds, for energy that is never negative (`einstein_iff_most`). At that temperature
  what is held is out of reach: the share in which only modes within reach of a given energy are excited goes to zero
  (`horizon_out_of_reach`). At any other fixed temperature `1/β₀` at least the share `1 - 1/β₀` of a large crossing is wasted
  (`least_waste`), so Einstein's equation leaves no matter to cross (`no_matter_away`). Taken: that a horizon's area is this limit, which
  is the premise that spacetime is read from the whole, made exact; that a horizon is a view of the whole in a thermal state; and
  crossings of every size. Not shown: that a horizon wastes the least it can.
- `HorizonCoupling`: **which modes a horizon couples to.** Energy in a mode that the horizon does not couple to is dissipated, all of it
  (`uncoupled_produces_entropy`), and Einstein's equation holds when nothing is dissipated. A horizon that couples to the modes `S` can
  absorb what the modes `K` carry, in any amount and with as little dissipation as we like, exactly when the primes in both are not thin
  (`canAbsorb_iff`). No finite set will do (`finite_never`). A horizon that can absorb every kind of matter couples to every mode, but for
  a thin set, and that is enough (`couples_to_all`): the principle of equivalence, asked of the whole. Not shown: what makes the horizon
  couple to a mode. **When it exchanges with them.** The core's axioms, asked at every cut of one light ray of the horizon. No entropy is
  gained after its energy has crossed (`done_when_crossed`: the second law). No cut dissipates heat exactly when the entropy comes, at
  each cut, in proportion to the energy that has still to cross (`reversible_iff`), and that is Einstein's focusing of the ray
  (`focusing_iff`). Until the matter begins to cross, the entropy gained grows by `e` in each `ħ/2πkT` of the horizon's own time
  (`grows_ahead`). That the area of an event horizon grows in this way ahead of the matter is known; that this is when the exchange
  happens is the area axiom. Taken: those axioms at every cut, and that a ray's area answers only to what crosses it.
- `OneRule`: why area, and not something else. Suppose that what a crossing registers is read from the curvature by one linear rule, the
  same for every observer and at every point. There is only one such rule, up to a factor, and it reads the change of area
  (`Rule.eq_focusing`). Then Einstein's equation holds exactly when nothing is wasted (`Reads.einstein_iff_nothing_wasted`). About area
  it needs only one crossing that registers something and adds area, which makes gravity attract. The strength of gravity is left
  free. That a crossing registers what it reads from the curvature is still assumed.
- `WholeReadings`: area and registration, joined in the whole. They are not tied to each other. Each is read off one whole of any
  size: it adds over independent excitations, and never falls when the whole's energy grows. A whole has only one such reading, up to a
  factor (`one_reading`), so area counts what is registered, with one constant at every horizon (`OneWhole.area_counts`). For the
  prime modes that one reading is `log n` (`prime_whole`). This is as strong as `area_counts`, not weaker (`of_registers`). Why area is
  a reading of the whole is still assumed.
- `WholeCells`: the core asks more than it needs. If registrations come in whole cells, area cannot count them exactly unless nothing
  crosses (`exact_cells_force_vacuum`). Let area count them up to a vanishing share for large crossings, and Einstein's equation
  still holds **exactly**, if and only if the heat wasted is a vanishing share too (`einstein_iff_waste_vanishes`). Every solution in
  which area does not shrink has such crossings, each a whole number of bits (`exists_nearly`).
- `ThreeSlots`: why the job has three indices. Two holders and one record make three parties, and each index is shared by two of
  them. At `9/4` the record reads the index it does not share at `n^(1/4)`: it keeps a quarter of that index's digits. So a
  direction of the record is not an index of the job. Their numbers agree, and nothing more is claimed.
- `EfficientRecord`: the same shape from the other end. A record with one time count that keeps the pace `n^(9/4)` can only have three
  indices and three directions, and two holders (`shape`). With `ThreeSlots` this means that "two holders" and "`9/4`" are one
  assumption, not two: in a record with one direction for each index, either gives the other.
- `PrimePairs`: why two holders. Two prime modes come back into exact phase, and three never do, because factorisation into primes is
  unique (`no_triple_aligns`). If a holder is one prime mode, a registration in one exact phase has two holders, and then three
  indices and `9/4` follow (`nine_fourths_of_primes`). That a holder is a single prime mode is assumed.
- `PrimeMixtures`: what that assumption is worth. Holders may be mixtures of prime modes, and there are still two, if no mode is shared
  and all meet at one `t`. With a shared mode, separate meetings, or only summed signals in agreement, three fit. Also, if the record
  has no frequency of its own, no index passes between three parties; that it passes between at least two is assumed (`pair_of_beats`).
  When things meet: three holders that meet in pairs, with no mode in common, need three different moments
  (`pairwise_needs_distinct_events`). In one registration, the moment the holders share and the moments at which each comes back to
  the record are all different (`registration_events`). For the primes 2 and 3 they are `2π/log(3/2)`, `2π/log 2` and `2π/log 3`.
- `Whole`: the high-dimensional whole itself, beside the core: one reversible evolution of all the prime modes on the infinite torus,
  never repeating (`flow_injective`), with the `log p` independent over ℚ (`log_independent`) and every finite reading dense at
  arbitrarily large `t` (`dense_reading`, Kronecker by Weyl's proof). So any finite record, read through distinct primes at any
  resolution, is visited in every combination (`visits_after`).
- `WholeCut`: the wave that a horizon cuts (`Cut`) and the state of all the prime modes (`Whole`) are one object. A view and a record are
  two readings of it, and the record is the view without its interference (`view_diag`). In the uniform state the view has no entropy,
  while a record of the same steps holds `d log N` (`view_holds_nothing`). So that entropy belongs to the making of the record. Which
  state is a horizon's vacuum is not shown.
- `WholeJoin`, `WholeRecord`: the thesis, proved for the whole, and the core's crossings read off it. See the top of this page.
- `BeatTicks`: where a record's combinations come from. Not from one registration's own beats: read at one `t`, the three beats of two
  holders and the record are locked, so some combinations are never reached (`triangle_not_shared`). From the whole: its evolution visits
  every combination at one `t`, so the visited set shares its separations (`whole_supplies`). Open: that a visit is a registration,
  alignment with enough energy (premise 20, `VisitRegisters`).
- `Alignment`: when a visit registers (premise 20). Take any `N` prime modes the record does not read. At arbitrarily large `t`, at one
  value of it, the record is in any combination and those `N` modes are as close to the fold's phase as we like, so their collective mode
  carries more than any `E < N` (`aligned_visit`, from the whole's density). With the named threshold "a visit registers when the
  collective mode carries at least `E`", every combination is registered (`visitRegisters`). Above `E = N` nothing registers, by the
  triangle inequality alone (`never_registers`); at `E = N` only the fold does, for `N ≥ 3` (`edge_registers_iff`). The size of `E` comes
  from the whole too: any bath of other modes carries `1` on average (`bath_mean`; the cross terms of distinct modes vanish), read as `kT
  = 1`, and erasing a bit costs `kT ln 2` (`erase_bit`). If the bath's mean could pass as well, one mode would register at every `t`
  (`one_registers`). If only the excess can (assumed), `E = 1 + ln 2` (`enough_eq`), so one mode never registers and any two do (`two_le`,
  `aligned_visit_bath`), at some visits and not at others (`selects`). At exact alignment away from the fold there are exactly
  `PrimePairs`' two (`exact_two`). Assumed: the bath's mean as `kT`, the excess as what transfers, the coupling `1/N`.
- `NullEnergy`: horizon area never shrinks, light is focused, and the energy that crosses is never negative, all from entropy being
  nonnegative.
- `OneSetting`: joins horizon phase room `η` (`Jammed`), `α = G m² / ħ` (`Settings`), the coupling-to-energy scale `gammaSq`
  (`CouplingIsEnergy`), and the thermal common-mode scale `cSq` (`Favoured` / `PartlyLocked`) under one `GravitySetting`. Scaling
  `η ↦ lam · η` co-scales all four couplings by `lam⁻¹` and the Chandrasekhar-scale body ceiling by `lam^(3/2)` (`rescale_eta`,
  `more_room_weakens_all`); every positive `η` favours a strictly partial common-mode lock (`partly_locked_of_setting`). Taken: the
  dimensional identifications tying `G, cSq, gammaSq` to fixed reference scales `(ħ, m, r, kT, τ)`. Not shown: what selects `η`.
- `UnclockedContest` (premise 31): two parts of one prime whole probed in metatime with no clock coordinate. Compatible probes add no
  cost (`compatible_probe_no_cost`); conflicting probes force at least one reject or fresh recommit mode
  (`conflict_forces_reject_or_recommit`, `k_disjoint_conflicts_drain_capacity`); locking lowers free dimension reversibly
  (`probe_reduces_shared_dimension`); reconfiguration between probes is half a turn away and approached by the whole's own flow with
  nothing written (`timeless_reconfiguration_between_probes`).
- `ReversibleCycleUpkeep` (premise 32): reversible cycling loses nothing (`reversible_cycle_lossless`); every locked low-D anchor drifts
  out of any proper window `w < π` (`anchor_exits_window`) at rate `≥ 1 / (N w)` (`anchor_relock_rate_lower_bound`), falling
  exponentially across `n` modes (`more_modes_lower_upkeep_rate`); `R ≥ 1` finite-bath resets strictly exceed `R kT ΔH` and never blank
  an uncertain anchor exactly (`cycle_reset_heat_strictly_positive`).
- `SaturationHorizon`: joins `ModeSaturation`'s prime-mode ceiling `modeRoom s = ∑ p ∈ s, log p / (p - 1)` directly to
  `Jammed.einstein_of_matched` (`saturation_meets_jammed_einstein`), proves excess energy overflows into modes strictly disjoint from `s`
  near `β = 1⁺` (`overflow_into_bulk`), and links larger pinned sets `s₁ ⊂ s₂` to strictly weaker `G`, `alpha`, `gammaSq`, `cSq`, and
  higher body ceiling via `OneSetting` (`more_pinned_modes_weaker_G`).
- `SubstrateCompetition` (premise 29): reused storage corrupts an active lock (`reused_storage_corrupts`), finite pools enforce
  zero-sum crowding (`finite_pool_zero_sum`), collective prime locks beat any bounded-size upkeep rate
  (`collective_lock_beats_any_upkeep_rate`), and the infinite whole escapes finite crowding (`infinite_whole_escapes_zero_sum`).
- `ReversibleAlgebra` (premise 33): packages the prime flow as a Haar-measure-preserving group homomorphism `ℝ → Perm State`
  (`flowPerm_hom`), every lock as a measure-preserving involution (`lockPerm_involution_and_haar`), controlled-lock programs as
  bijections (`made_is_bijective`), unique factorisation as lossless dense flow (`unique_factorization_gives_lossless_flow`), and
  contrasts them with non-invertible, non-translatable finite shadows (`record_shadow_loses_invertibility`).
- `CollapsedSubstrate2D`: connects the `rust/dark-substrate` simulations to `SaturationHorizon` — 2D harmonic logarithmic potential vs.
  3D Keplerian falloff (`twoD_harmonic_flat_rotation`, `threeD_keplerian_decay`), fourth-power baryonic Tully–Fisher scaling
  (`btfr_fourth_power`), three-phase simplex dark-to-visible ratio (`three_phase_dark_ratio`), and additive phase room across disjoint
  2D pockets (`twoD_pocket_area_excess`).
- `FoldEmergentDarkMatter`: links the emergent-fold ontology (`docs/ONTOLOGY.md`, `docs/FOLDS.md`) to universal crust/off-crust coupling
  (`off_crust_gravitates_equally`), unbounded fold overflow above any target dark-to-visible ratio (`fold_overflow_exceeds_any_dark_ratio`),
  exponential fold-clock slowdown with cut dimension (`fold_clock_slows_with_dimension`), the cosmic-horizon pinning threshold
  `a_H = c H / (2π)` with redshift scaling (`cosmic_horizon_pinning_threshold`), and hybrid screened excess (`hybrid_fold_screened_excess`).
- `Non3DPhysics`: formalises four non-3D sectors beyond dark matter (`rust/non3d-physics`) — coherent `>3D` neutrino oscillations vs.
  3D decoherence (`neutrino_two_flavor_decoherence_flattens`), Bell/CHSH Tsirelson excess over every 3D local record
  (`chsh_exceeds_3d_local_bound`), `10⁻¹²⁰` 2D horizon-area suppression of volumetric vacuum counting
  (`horizon_area_cap_suppresses_3d_vacuum`), unitary 2D semion braiding escaping `σ² = 1` (`braid_square_nontrivial_in_2d`), and universal
  coupling with finite crust room (`non3d_universal_gravity_and_room`).
- `PartialDimensionAndBraids`: proves composites and prime powers collapse to zero-detuning relations
  (`composite_collapses_resonance_to_zero`), distinct primes never resonate over `ℤ` (`distinct_primes_never_resonate`), continuous
  Rényi-2 partial dimensionality interpolates strictly through `(3, 4)` (`partial_dimension_interpolates_3_to_4`), and formalises the
  blindly rediscovered Jones–Temperley–Lieb braiding curve (`jones_temperley_lieb_curve_bounds`, `fibonacci_golden_ratio_point`).
- `MisalignedMatter`: formalises the single-substrate bifurcation into `3+1`-aligned baryons and self-collisionless dark matter
  (`crust_alignment_gravity_invariant`, `highd_bulk_is_self_collisionless`, `alignment_threshold_bifurcation`,
  `haar_crust_minority_bound`, `partial_alignment_fractional_dim`).
- `ThoughtExperiments`: the puzzles before 1950, sorted by whether a statement belongs to the system or to its record: the train, the
  twins, the hole, Loschmidt, Zermelo, Maxwell's demon, Szilard, two slits, the EPR pair and Schrödinger's cat. The core theorem
  becomes: Einstein's equation holds exactly when a demon at every horizon breaks even. **[Read the page](docs/THOUGHT_EXPERIMENTS.md)**,
  which also lists what is not covered.
- `Pinned`: where the third dimension is pinned, time stops ticking.
- `ClockRates`: the elevator, the rotating disk and the photon box. Each place keeps its own count, and the whole need not have one.
- `ThermalState`, `SecondLaw`: heat is `kT` times the entropy removed plus `kT` times what is left behind in the bath, exactly. So the
  second law is a theorem about reversible steps. A bit that the drive holds a copy of costs nothing to reset. What the drive cannot
  read costs at least `kT` times its entropy.
- `QuasiStatic`: no finite bath clears a record perfectly, and none does it without waste. Both shortfalls can be made as small as we like.
- `Reached`: what "the vacuum leaves the least room" comes to. It follows when the cap bounds every view and the vacuum's view fills
  it (`holds_of_fills`), but that says no more than the balance itself (`fills_iff`): the view and the cap in `Cut.Holds` are chosen
  for each crossing, so the row stays until a cap fixed in advance, read from the whole, is shown to be filled. Filling need not be
  exact. Views whose room at the vacuum goes to zero give the balance exactly, if one bound `C` holds the room within `C x²` of its
  tangent (`balance_of_nearly_fills`); one view gives the slope to within `2 √(C ε)` (`abs_slope_le_sqrt`); and without one `C` any
  slope fits (`any_slope_without_one_curvature`). Changes of the wave in one direction give one side only (`le_of_nearly_fills_ahead`).
- `PhaseCut`: the gravity step without entropy. Energy over temperature at a horizon is the phase that the crossing energy gains in one
  full period of the boost (`entropy_is_phase`), and the observer's acceleration cancels from it (`phaseAcross_eq`). That much is known:
  it is `2π` times the change of the boost's generator (Chirco, Haggard, Riello and Rovelli, 2014). Let that phase be read from the
  curvature by one linear rule, the same for every observer and at every point. Then area reads the phase, and Einstein's equation holds
  (`einstein_of_one_rule`). No entropy, temperature or area is put in, except one crossing that brings phase and adds area. This is as
  strong as the premises it stands beside, not weaker (`one_rule_of_einstein`). That the curvature reads the phase at all is still
  assumed.
- `HorizonDecoherence`: how long a horizon goes on decohering a body. A body held in a superposition of two places decoheres without bound
  exactly when the spectral density at the horizon has infinite low-frequency weight, `∫ dμ/ω² = ∞`. A warm horizon with friction has it,
  and decoheres the body at a steady rate. Area quantisation gives a gap, and so does a coupling to one mode of the whole at a time. Joint
  observables of two modes have no gap. So with a finite total coupling a horizon must couple to modes jointly. `OutsideClock` has the
  other way, with no finite total. **Why it would be joint: things cross a horizon, and then have crossed.** From one mode at a time, the
  energy flux is even for ever: over any long stretch, wherever it is taken, about the same amount crosses (`single_modes_even`), so a
  quiet stretch has a longest length (`no_long_quiet`). From two modes jointly it can be quiet for as long as we like, with the same
  constant part and the same total amplitude (`two_modes_quiet`). So a horizon with quiet stretches of every length does not couple to one
  mode at a time (`quiet_needs_coherence`). Taken: that horizons have such stretches, at a bounded total amplitude, in the time that the
  whole's parameter `t` gives. Not shown: how strong the joint coupling is, or what interaction makes it.
- `HorizonZeta`: decoherence by a horizon that couples to all the levels of the whole jointly, each transition as strong as the product of
  its two levels' Boltzmann weights. It is exactly `2 ∫₀ᵀ (T - u) (|ζ(β + iu)|² - ζ(2β))/ζ(β)² du`, with the spectral form factor of the
  levels `log n`. It passes every bound exactly when `β ≤ 3/2`, and as the whole comes to its own temperature it grows in proportion to
  the time. One mode `p` alone looks like area in quanta of `4 log p` Planck areas. The strengths are taken, and the size of the rate is
  open.
- `HorizonFriction`: **a horizon that obeys eigenstate thermalisation decoheres a body steadily.** The product of populations in
  `HorizonZeta` is replaced by the rule that is standard for a thermal system: matrix elements are smooth in the energies (`ETH`). Then
  near `β = 1` the decoherence is steady, at a rate that does not vanish, for a time exponential in `ζ(β)` (`decoherence_linear_long`,
  `decoherence_le_linear`). The factor `coth(πω/κ)` comes from the thermal state of the whole and is not put in
  (`fluctuation_dissipation`). The response at low frequency is still put in: see `HorizonDissipation`.
- `HorizonDissipation`: **the dissipation of a horizon, with no constant beyond the area limit `η`.** Let the shear that a perturbation
  makes count as an energy flux. Then it is viscous (`own_energy`). If the horizon's oscillators are to absorb that energy and no other,
  the friction in `HorizonDecoherence` has to be `η/8π²` times the square of the strain, integrated over the horizon (`size_iff`). This is
  Hawking and Hartle's result (1972) with `G = 1/4ħη`, and for a hole without spin it is Poisson's formula for tides (by hand). It is
  Einstein's number, not a prediction. That the coupling of the whole has this size is not proved.
- `Bind`: **two systems that never act on each other are entangled through a mode that they share.** Each only couples to the shared mode,
  and every step can be undone. Taken round a closed loop in phase space, the mode returns to its state and leaves a geometric phase, and
  the joint phase of the two goes by the product of their coupling strengths (`loop_phase`, `entangles`). If the path goes back the way it
  came, there is no interaction (`isProduct_of_retraced`). It gives the joint phase of the exchange that `Mutual` puts in
  (`exchange_from_coupling`). The physics is known, from ions in traps. That there is a shared mode, and that systems couple to it, is
  taken in place of the exchange. Any distance is not shown.
- `Favoured`: **coupling to one common mode is thermodynamically favoured.** Any number of systems couple to one common mode, and none
  acts on another. With the mode fixed they are independent; with the mode integrated out the Boltzmann weight goes by the square of the
  total coupling strength (`independent_given_mode`, `weight_eq`). One group on one mode is favoured over two groups on two
  (`one_mode_favoured`). With enough systems, however weak the coupling, nearly all of the probability goes to every one coupling at full
  strength, with the same sign (`saturates`, and `saturates_one_sign` for coupling of one sign, as mass has). The physics is known, from
  mean-field magnets. The Boltzmann weights are taken. The correlations are built from pairs: many-body ones that are not are still open,
  and so is any dynamics.
- `PrimeOscillator`: **a prime mode is a harmonic oscillator, so it can be the shared mode that `Bind` asks for, with nothing added to
  it.** Its levels are evenly spaced and none has negative energy (`shared`, `inWhole_forward`). A displacement can be undone, and it
  takes the ground state to a superposition of every level of the mode (`displace_spreads`). `Bind` put in by hand that the mode rotates
  between the displacements. The whole's own evolution does that, at the frequency `log p` (`evolution_rotates_displacement`). So constant
  coupling, on at every quarter period, closes the loop: the mode returns to its state, and a geometric phase is left by the square of the
  coupling strength (`evolution_closes_loop`). Displacement operators and coherent states are well known. Not shown: why anything couples
  to a mode, and the same for many modes at once, whose periods have no common multiple.
- `CouplingIsEnergy`: **coupling strength is energy, with one constant for everything.** Let coupling strengths add when systems are put
  together, and never fall as the energy grows. Then nothing else will do (`coupling_is_energy`; this is the easy case of a theorem of
  Erdős). The coupling is built in the forward whole, as a displacement of one prime mode controlled by the system beside it. It keeps
  lengths and makes no negative energy (`coupling_norm`, `coupling_forward`). Over one period of the mode it adds to the whole's own
  evolution a geometric phase by the square of the coupling strength (`evolution_phase`). So two systems together have a phase that
  neither has alone, by the product of their energies (`joint_phase`, `joint_phase_of_additive`). Read coupling strength as mass, and that
  is the form of the equivalence principle and of the product of the masses in Newton's law. Not shown: why systems couple at all, what
  the constant is, any distance, and the same for many modes at once.
- `SharedModes`: **an interaction through many prime modes, and when it leaves no record.** Each mode that carries it keeps a
  displacement, which is a record of the systems. The periods of the primes have no common multiple, so the record is never quite gone
  (`decay_pos`), but for weights of finite sum it comes as near to gone as we like, again and again (`decay_recurs`): this alone gives no
  dissipation. At a fixed total strength, no record is left in a limit exactly when the weight of every single mode goes to zero
  (`clean_iff`), and the interaction is still there (`clean_phase`). Why anything couples is not shown.
- `FiniteEnergy`: **an interaction of finite energy leaves no complete record.** The total strength is an energy (`phase_near`), and no
  mode of a prime is slower than `log 2`. So the record is at most `2 / log 2` times the energy (`record_le`), or three times that with
  the heat of the modes, down to the fold (`warm_le`). A finite energy that meets the fold leaves none (`fold_is_clean_warm`).
- `OutsideClock`: **a record that grows steadily outside a horizon, from modes coupled one at a time.** At the Killing time `T` the affine
  distance to the horizon is `exp (-κ T)`. Couple a body to every prime mode by itself, with the weights `1/p` of the fold, and let it go
  at `T`. The record is `κ T / 2` to within a constant (`record_steady`), and its energy grows as `exp (κ T)`, the blueshift
  (`energy_grows`, `record_le_energy`). Of all thermal weights `p^(-a)`, only the fold's give a record that is always finite and has no
  bound (`fold_forced`). To come nearer to the horizon is to come nearer to the fold (`letting_go`). The law is the known one, and the
  mechanism is not: here fast modes count, when the body is let go. A vacuum that is thermal in the sense of the KMS condition has such
  weights (`weight_of_thermal`). Taken: that condition, that a mode couples with its weight, the shape of the pulses, and the strength of
  the coupling, set to one.
- `CoupledOscillators`: **two oscillators that are detuned pair by pair still have resonances of many modes.** Between `n` pairs some
  relation is detuned by no more than all of them together over `2 ^ n - 1` (`exists_small_detuning`), and among bounded modes, the nearer
  to resonance, the more it joins (`small_detuning_needs_many`). For the same coupling it lowers the free energy more than any pair can
  (`many_modes_favoured`). Coupled for long enough it goes over fully where a pair cannot, if the coupling does not fall too fast with the
  number of modes, `1 < 2 l²` (`transfer_complete`). Neighbours `n`, `n + 1` are examples (`neighbours`). One relation at a time, with the
  coupling put in: nothing is shown to form. The pieces are known (resonances of higher order, Rabi oscillation, Størmer, Baker).
- `SuperposedBodies`: **decoherence by a horizon, and entanglement of two bodies by gravity, rest on one input.** The core has one
  geometry, and does not say what it does for a body in a superposition of two places: follow the superposition, or its mean. Take as
  input that gravity between bodies held in place is a linear map of the one wave. Then it follows the superposition (`follows_wave`), and
  with no which-path information left two bodies are entangled exactly when the fringes of one depend on where the other is
  (`entangled_iff`). `HorizonDecoherence` rests on the same input, since a horizon does not decohere branches that act on it alike, and a
  field that lets a horizon decohere a body can entangle a pair (`entangles_of_decoheres`). The exchange of two modes in `Mutual` is a
  controlled phase (`exchange_is_controlledPhase`). **This can be tested in a laboratory**, though not with what has been built so far.
  Ordinary quantum gravity says the same, so it is a test to pass and does not single this programme out. The argument is known (Feynman
  1957). That gravity is such a map is not proved.
- `Collapse`: where gravity closes up a small volume, its shape bounces between three walls, and the bounces generate all of `SL(2, ℤ)`
  (`whole_numbers`). Hartnoll and Yang ([2025](https://arxiv.org/abs/2502.02661)) found that the quantum eigenstates of this motion are
  free oscillators of energy `log p`, with one phase for each prime `p`. So each of them is a state of the whole (`eigenform_is_state`).
  None is on the orbit of the whole's own evolution (`eigenform_not_on_orbit`), and the orbit comes as near to each as we like
  (`orbit_approximates_eigenform`). Taken from others: that Einstein's equation comes down to this motion where space closes up (Belinsky,
  Khalatnikov and Lifshitz, proved only in special cases), that its eigenstates can be chosen as Hecke eigenforms, that their phases are
  real (Ramanujan's conjecture), and that their `L`-series have no pole. Not shown: that the states of different places are one state.
- `FirstLaw`: why a crossing wastes nothing. To first order, a record in its thermal state takes in energy only as `kT` times the
  entropy it gains (`clausius`). So Einstein's equation needs no condition on waste, and none on the sign of the energy
  (`einstein_iff_absorbed`).
- `Geometry`, `Focusing`, `Curvature`: the curvature of a real metric, the focusing of light, and the Clausius relation for them.
- `Einstein`: the core's theorem for real curvature and finite exchanges. What a crossing wastes is the amount by which Einstein's
  equation fails there (`waste_is_the_defect`).
- `Matter`, `Unruh`, `AreaCount`: conserved energy, the temperature of a horizon, and why the count is area.
- `Together`, `Expanding`: all of it in one theorem, for any number of directions and then from the primes, and a universe in which
  every premise holds. All that the core starts from holds there at once, and no crossing wastes heat (`registers_hold`).

---

## Chapters: Not Yet Connected

These results are proved, and the core theorem uses none of them. Each stays here until it derives an assumption of the core or
follows from it. Then it moves to `Hangs/`.

| Chapter | What it proves | Possible connection |
|---|---|---|
| `S0` Homogeneous substrate | A finite lossless system has no arrow; an infinite one can | Used on the thought-experiments page (Zermelo) |
| `S1` First fold | A fold makes information, at most `β` times the locked energy | The entropy that a crossing registers |
| `S2` Primes | Prime oscillators align once; the Bost–Connes change at `β = 1` | `PrimePairs`, where two primes meet and three do not |
| `S3` Dimensional thermodynamics | Erasure costs `kT ln 2` a bit; the cheapest translator is as big as the job | The heat step of the core |
| `S4` Reversible programs | Hysteresis needs memory, `2^n` states for `n` latches | None yet |
| `S5` Cross-domain cascade | Records that do not translate need a bigger translator | Its translator theorem is superseded by `Thesis`, which gives the exact size |
| `S6` Emergent spacetime | Stable orbits need `d < 4` | A check inside assumed space, not a derivation |
| `S7` Classification | Which of six kinds of architecture hold every memory, and which have a lossless arrow of time | Comparison only |
| `S8`, `S9`, `S11` | Ensembles, living systems, relaxation of a fold | None yet |
| `S10` Quantum horizon bridge | A `CNOT` leaves a dephased record; area per bit | Overlaps `Core/Chain` |

`Chapters/Capstone.lean` bundles their headline results. It is not the core theorem.

---

## Granular Science Modules (`domains/`: Lean 4 + Rust)

Domain-specific formalizations and pure-`std` numerical evaluators live in [`domains/`](domains/README.md), separate from the spine:

| Science | Lean 4 Bridge | Rust Evaluator | What It Checks |
|---|---|---|---|
| **Neurophysiology** | `Domains/Neurophysiology.lean` | `neurophysiology.rs` | Channel hysteresis (`−70 / −55 mV`), `2^n` bank floor, resting hold (`0` ticks) vs. spike cycle (`2` ticks, `≥ 2 k_B T ln 2`), cortical ingress leverage |
| **Molecular Biology** | `Domains/MolecularBio.lean` | `molecular_bio.rs` | Proofreading error decay (`q^r`), ATP budget ceiling, binary membrane/conformational fold (`I ≤ β L`) |
| **Turbulence & Fluids** | `Domains/TurbulenceFluids.lean` | `turbulence_fluids.rs` | K41 `3 × 3/4 = 9/4` exponent & `d = 3` matching, `Re^{9/4}` monotonicity, subgrid erasure floor |
| **Quantum Chemistry** | `Domains/QuantumChemistry.lean` | `quantum_chemistry.rs` | Unimodal Goldilocks turnover (unique min at `k = m`), coherent transport `ΔH = 0`, room-temp `kJ/mol` scale |
| **Machine Learning** | `Domains/MachineLearning.lean` | `machine_learning.rs` | Finite latent space bridging incompatible projections under budget `P`, exhaustive 2-bit mismatch witness |
| **Criticality & Sloppy Layers** | `Domains/Criticality.lean` | `criticality.rs` | Sloppy FIM compression, Barato–Seifert TUR floor, 2D Ising `ν = 1` divergence ([notes](domains/CRITICALITY_STUDIES.md)) |
| **Quantum Horizon Evaluator** | `S10_QuantumHorizonBridge.lean` | `quantum_horizon.rs` | Exact 4×4 CNOT Stinespring dephasing (`1.0 → 0.5` local purity), `4 ln 2 · ℓ_P²` area/bit |
| **Dark Bulk & Relaxation Arch** | `S11_FoldRelaxationAndPredictions.lean` | `cosmology_dark_bulk.rs` | `R_GL = 1 + δA_dark / δA_EM > 1`, fold–crumple–relaxation arch (`0 → >0 → 0`) |

```bash
lake build Domains
cargo test --manifest-path domains/rust/Cargo.toml
cargo run --quiet --manifest-path domains/rust/Cargo.toml
```

## Build and Verify

```bash
./verify.sh   # source audit, all three Lean libraries, the axioms of every headline theorem, and the Rust tests
```

`#print axioms` is run on every headline theorem and may show only `[propext, Classical.choice, Quot.sound]`.

## Documents

- **[Anomalies, Testable Predictions & Warrant Audit (`docs/ANOMALIES_AND_PREDICTIONS.md`)](docs/ANOMALIES_AND_PREDICTIONS.md)** — Honest
  separation of lab-testable predictions (Goldilocks V-curve, silent holds vs. spontaneous collapse heating), ensemble cosmology (`w₀–wₐ`
  hints vs. `ΛCDM`), and speculative structural lenses (neutrinos, dark matter).
- **[docs/Dimensional_Unification_Field_Guide.pdf](docs/Dimensional_Unification_Field_Guide.pdf)** — 8-page illustrated plain-English
  Field Guide (HTML source: [docs/field_guide.html](docs/field_guide.html)).
- **[PAPER.md](PAPER.md)** — Full exposition, theorem-to-Lean map, explicit warrant boundaries, and interpretive horizon.
- **[docs/THOUGHT_EXPERIMENTS.md](docs/THOUGHT_EXPERIMENTS.md)** — Thought experiments before 1950, sorted into system and record.
- **[DISCOVERIES.md](DISCOVERIES.md)** — Scrap ledger of pruned discoveries and satellite results retained in `todd866/nine-fourths`.
- **[ROADMAP.md](ROADMAP.md)** — Completed milestones (`S0`–`S10`, `Domains`, Rust) and next high-value physics proofs.

## Companion Repositories

- [`todd866/dimensional-unification`](https://github.com/todd866/dimensional-unification) — The smallest form of this: one theorem and
  what it assumes.
- [This repository](../../README.md) — Full research repo (`WholeField.lean`, `RecordDimension`, `OmegaNetworks`, `Program`, and the
  *BioSystems* paper).
- [`todd866/coherence-time-biosystems`](https://github.com/todd866/coherence-time-biosystems) — Biological oscillator assemblies and
  registration rate bounds.
- [`todd866/42`](https://github.com/todd866/42) — Low-dimensional game theory, ethics, and social structure above the physics spine.
- [`todd866/deep-thought`](https://github.com/todd866/deep-thought) — High-dimensional topology of local laws and global obstructions.
