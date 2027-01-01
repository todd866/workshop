# How much of a flow can a shared clock capture?

A clock can tell us **when** to look. How many independent measurements do we still need at those times? The first two calculations separate the cost of timing from the cost of representing a velocity field. Three contests ask which phases and scales competition selects in a shear receiver. Two studies ask how a local connection can supply a shared signal and how a finite population can retain it. The last five studies ask how the load can correct a circuit duration, when that correction pays for itself and how local contacts can find a signal that survives changes in sensor gain.

| Question | Result | Evidence |
| --- | --- | --- |
| [How many times must we sample a smooth shear?](SHEAR_OCTAVE.md) | At fixed relative sensitivity, roughly a constant times $\sqrt K$ snapshots suffice and are necessary for modes $K$ through $2K$. At extreme precision every mode can need its own time. | Written heat-kernel and sampling argument, [18 Lean lemmas](ShearOctave.lean), [exact control and numerical grids](shear_octave.py) |
| [How many spatial patterns can a single collapsing flow require?](COLLAPSE_RANK.md) | Under the stated whole-space estimates, approximating $n$ selected changes to sufficiently small relative error requires at least $n(\beta-\varepsilon)^2$ fixed linear patterns. Two readers can alternate without knowing the endpoint time. | Conditional analytical argument, [12 Lean results](CollapseRank.lean), [exact controls](collapse_rank.py) |
| [Can competition select the phase table behind the two nine-fourths?](SHEAR_RACE.md) | Charging for output power and coarse addresses forces the address exponent in one shear family. A sampling limit also selects a hierarchy of three phase rates. | [14 Lean results](ShearRace.lean), [finite contests](shear_race.py) and written arguments |
| [Can two independently wired receivers discover a common phase ladder?](SHEAR_LOOP.md) | A hidden three-way correlation rewards closing contacts. Minimum damping picks the cadence. A rate preference selects the exact ladder. | [20 Lean results](ShearLoop.lean), [exact controls](shear_loop.py) and written arguments |
| [Can competition select the matrix side as well as the phase width?](SHEAR_SCALE.md) | Two resource stages and transmission loss select both scales. Irregular shared readings can beat independent timing. | [24 Lean results](ShearScale.lean), [finite checks](shear_scale.py) and written arguments |
| [Can costly local connections create a shared timing signal?](SHEAR_TAP.md) | Independent rotors supply overlapping packets. A reversible split can spread despite a private cost, depending on how groups form. | [25 Lean results](ShearTap.lean), [finite checks](shear_tap.py) and written arguments |
| [Can a population find a shared pulse connection from zero and keep it?](SHEAR_SEED.md) | With rare mutation, discovery needs bounded mean proposals at fixed resolution. Mean residence grows at least exponentially with founder count. | [21 Lean results](ShearSeed.lean), [finite checks](shear_seed.py) and written probability arguments |
| [Can the load correct its own timing error?](SHEAR_TRIM.md) | A terminal velocity component gives a signed correction. The circuit can approach a nearby integer from a quarter-turn error, given a calibrated feedback path. | [13 Lean results](ShearTrim.lean), [numerics](shear_trim.py) and a written transport estimate |
| [Can useful work select the feedback that corrects a clock?](SHEAR_BID.md) | A signed response can spread from zero despite its private cost. Concentration at fixed selection strength requires founder count to outgrow period squared in this contest. | [21 Lean results](ShearBid.lean), [numerics](shear_bid.py) and written population arguments |
| [Can local contacts find the timing signal without a wired sensor?](SHEAR_PAIR.md) | Two leads can find the corrective placement by local moves. Paying for each silent contact can delay assembly exponentially even when the completed pair wins. | [25 Lean results](ShearPair.lean), [finite checks](shear_pair.py) and a written selection argument |
| [Can a timing circuit evolve if its first contact always hurts?](SHEAR_RELAY.md) | A costly first contact can pass on a second edit before fixation. This changes the mean discovery bound from exponential to polynomial in a specified contest. | [20 Lean results](ShearRelay.lean), [interval checks](shear_relay.py) and written transport and population proofs |
| [Can selection find a timing signal when the sensors change gain?](SHEAR_CROSS.md) | The signed area of two readings corrects timing under changing sensor gains. Random reversal of the orientation can favour silence. | [20 Lean results](ShearCross.lean), [interval checks](shear_cross.py) and written selection proof |

**A concrete example.** On the 384-point shear grid, four snapshots cover 25 modes at a threshold of $e^{-0.1}$ of each mode’s own peak sensitivity. A single snapshot covers at most eight. Raising the threshold to $e^{-0.001}$ requires 25 separate times on that grid. These counts depend on resolution. Each snapshot contains a spatially resolved average. Four scalar readings would be a different experiment. The phases are present in the initial conditions.

**A counterexample to a tempting inference.** Many fixed spatial patterns can be needed even when a single rule generates them all by rescaling one profile. Growth of linear dimension alone cannot establish growth in independent information. The radial example tests this distinction and is not a fluid solution.

The second calculation takes selected estimates from [OpenAI’s Paper IV](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Robust-blowup-in-unforced-3D-Navier-Stokes-IV-Stability-of-a-self-sustaining-cascade-December-28-2026/paper.pdf) as hypotheses. This repository does not certify the upstream blowup claim. All twelve calculations assume ordinary physical time. None derives an irreversible record or extra spatial dimensions.

## Reproduce the results

From the Workshop repository root, use Python 3.11 or newer and the Lean 4.36.0 environment pinned by [the manifest](../../lean/mathlib/lake-manifest.json). Python uses only the standard library. The first seven Python commands include the exact checks. The final Python command adds the finest grid.

```sh
set -e
(
  cd checks/fluid-clocks || exit 1
  python3 -B collapse_rank.py
  python3 -B shear_octave.py
  python3 -B shear_race.py
  python3 -B shear_loop.py
  python3 -B shear_scale.py
  python3 -B shear_tap.py
  python3 -B shear_seed.py
  python3 -B shear_trim.py
  python3 -B shear_bid.py
  python3 -B shear_pair.py
  python3 -B shear_relay.py
  python3 -B shear_cross.py
  python3 -B -c 'from shear_octave import pde; pde(384, 8)'
)
(
  cd lean/mathlib || exit 1
  lake exe cache get
  lake env lean -j1 -DwarningAsError=true ../../checks/fluid-clocks/ShearOctave.lean
  lake env lean -j1 -DwarningAsError=true ../../checks/fluid-clocks/CollapseRank.lean
  D="$(cd ../../checks/fluid-clocks && pwd)"
  R=$(mktemp -d)
  lake env lean -j1 -DwarningAsError=true -R "$D" -o "$R/ShearRace.olean" "$D/ShearRace.lean"
  LEAN_PATH="$R" lake env lean -j1 -DwarningAsError=true -R "$D" -o "$R/ShearLoop.olean" "$D/ShearLoop.lean"
  LEAN_PATH="$R" lake env lean -j1 -DwarningAsError=true "$D/ShearScale.lean"
  lake env lean -j1 -DwarningAsError=true "$D/ShearTap.lean"
  lake env lean -j1 -DwarningAsError=true "$D/ShearSeed.lean"
  lake env lean -j1 -DwarningAsError=true "$D/ShearTrim.lean"
  lake env lean -j1 -DwarningAsError=true "$D/ShearBid.lean"
  lake env lean -j1 -DwarningAsError=true "$D/ShearPair.lean"
  lake env lean -j1 -DwarningAsError=true "$D/ShearRelay.lean"
  lake env lean -j1 -DwarningAsError=true "$D/ShearCross.lean"
)
```

For an independent review, start with `CollapseRank.rank_floor`. In [the definition of `approx`](CollapseRank.lean#L75-L76), the approximant is the orthogonal projection onto the span of the supplied orthonormal family. The shell witnesses must be orthonormal. The observed changes can overlap. Then check the two uses of `ShearOctave.tangent` against the direction of the supporting line. The continuum estimates, the sampling asymptotics and the application of the rank theorem to the fluid are written arguments. The Lean files check the named steps.
