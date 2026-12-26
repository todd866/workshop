# Mutation testing of the core

The script lives here, in workshop, not in `todd866/dimensional-unification`: that repository takes nothing new (owner, 22 December 2026, the smallest possible unification). It reads the same core, so run it from this package:

    cd lean/dimensional-unification && python3 scripts/mutate.py --jobs 6

Run on `0454f90` with `python3 scripts/mutate.py --jobs 6` (built up to `Core/Chain.lean`, which imports the rest of the core). Survivors are unused within the core only; modules in `Hangs/` may still use them.

424 of 424 mutants run. Killed 380, survived 18, ill-formed 26, timeout 0, unknown 0.
Of the 398 that elaborate and finish, 380 (95%) break a proof.

| Where | Killed | Survived | Ill-formed |
|---|---|---|---|
| `Crossing.blank` (structure-field) | 1 | 0 | 0 |
| `Crossing.clear` (structure-field) | 0 | 0 | 1 |
| `Crossing.ends` (structure-field) | 2 | 0 | 0 |
| `Crossing.n` (structure-field) | 0 | 0 | 1 |
| `Crossing.starts` (structure-field) | 2 | 0 | 0 |
| `Crossing.unit` (structure-field) | 1 | 0 | 3 |
| `Crossing.ψ` (structure-field) | 0 | 0 | 1 |
| `HorizonGeometry.R_symm` (structure-field) | 1 | 0 | 0 |
| `HorizonGeometry.R` (structure-field) | 0 | 0 | 1 |
| `HorizonGeometry.TU` (structure-field) | 1 | 0 | 0 |
| `HorizonGeometry.T_symm` (structure-field) | 1 | 0 | 0 |
| `HorizonGeometry.T` (structure-field) | 0 | 0 | 1 |
| `HorizonGeometry.c_pos` (structure-field) | 4 | 0 | 0 |
| `HorizonGeometry.c` (structure-field) | 1 | 0 | 0 |
| `HorizonGeometry.deltaA` (structure-field) | 0 | 0 | 1 |
| `HorizonGeometry.deltaQ` (structure-field) | 0 | 0 | 1 |
| `HorizonGeometry.heat_flux` (structure-field) | 5 | 0 | 0 |
| `HorizonGeometry.raychaudhuri_area` (structure-field) | 4 | 0 | 0 |
| `HorizonGeometry.unruh_temp` (structure-field) | 7 | 0 | 0 |
| `HorizonGeometry.ħ_pos` (structure-field) | 4 | 0 | 0 |
| `HorizonGeometry.ħ` (structure-field) | 1 | 0 | 0 |
| `HorizonGeometry.η_pos` (structure-field) | 4 | 0 | 0 |
| `HorizonGeometry.η` (structure-field) | 1 | 0 | 0 |
| `HorizonGeometry.κ_pos` (structure-field) | 4 | 0 | 0 |
| `HorizonGeometry.κ` (structure-field) | 1 | 0 | 0 |
| `HorizonThermo.clausius` (structure-field) | 5 | 0 | 0 |
| `IsNull` (def) | 5 | 0 | 0 |
| `ProbDist.nonneg` (structure-field) | 5 | 0 | 0 |
| `ProbDist.prob` (structure-field) | 0 | 0 | 1 |
| `ProbDist.sum_eq_one` (structure-field) | 4 | 0 | 0 |
| `Registers.area_counts` (structure-field) | 4 | 0 | 0 |
| `Registers.crossing` (structure-field) | 0 | 0 | 2 |
| `Registers.heat_eq` (structure-field) | 3 | 0 | 0 |
| `SpacetimeDiffGeom.R` (structure-field) | 0 | 0 | 1 |
| `SpacetimeDiffGeom.T` (structure-field) | 0 | 0 | 1 |
| `SpacetimeDiffGeom.bianchi` (structure-field) | 15 | 0 | 0 |
| `SpacetimeHorizonField.c_pos` (structure-field) | 0 | 4 | 0 |
| `SpacetimeHorizonField.c` (structure-field) | 0 | 1 | 0 |
| `SpacetimeHorizonField.horizon_R` (structure-field) | 3 | 0 | 0 |
| `SpacetimeHorizonField.horizon_T` (structure-field) | 3 | 0 | 0 |
| `SpacetimeHorizonField.horizon_c` (structure-field) | 0 | 3 | 0 |
| `SpacetimeHorizonField.horizon_ħ` (structure-field) | 3 | 0 | 0 |
| `SpacetimeHorizonField.horizon_η` (structure-field) | 3 | 0 | 0 |
| `SpacetimeHorizonField.horizon` (structure-field) | 0 | 0 | 1 |
| `SpacetimeHorizonField.ħ_pos` (structure-field) | 0 | 4 | 0 |
| `SpacetimeHorizonField.ħ` (structure-field) | 1 | 0 | 0 |
| `SpacetimeHorizonField.η_pos` (structure-field) | 0 | 4 | 0 |
| `SpacetimeHorizonField.η` (structure-field) | 1 | 0 | 0 |
| `ThermalBath.hkT` (structure-field) | 4 | 0 | 0 |
| `ThermalBath.kT` (structure-field) | 1 | 0 | 0 |
| `ThermodynamicProcess.final` (structure-field) | 0 | 0 | 1 |
| `ThermodynamicProcess.heat` (structure-field) | 1 | 0 | 0 |
| `ThermodynamicProcess.initial` (structure-field) | 0 | 0 | 1 |
| `ThermodynamicProcess.second_law` (structure-field) | 5 | 0 | 0 |
| `basisVec_dotProduct_mulVec` (theorem) | 1 | 0 | 0 |
| `basisVec` (def) | 2 | 0 | 0 |
| `clausius_iff_einstein_standard` (theorem) | 24 | 0 | 0 |
| `clausius_of_einstein_field` (theorem) | 16 | 0 | 0 |
| `copy_isometry` (theorem) | 3 | 0 | 1 |
| `copy` (def) | 4 | 0 | 0 |
| `couplingConstant_eq_eight_pi_newtonG` (theorem) | 5 | 0 | 0 |
| `couplingConstant` (def) | 5 | 0 | 0 |
| `einstein_iff_nothing_wasted` (theorem) | 22 | 0 | 0 |
| `einstein_of_proportional_and_bianchi` (theorem) | 14 | 0 | 0 |
| `isNull_pythagorean` (theorem) | 22 | 0 | 0 |
| `isNull_time_add_space` (theorem) | 18 | 0 | 0 |
| `jacobson_einstein_equation` (theorem) | 21 | 0 | 0 |
| `jacobson_pointwise` (theorem) | 8 | 0 | 0 |
| `minkowskiMatrix` (def) | 7 | 0 | 0 |
| `minkowskiTrace` (def) | 0 | 1 | 0 |
| `newtonG` (def) | 7 | 0 | 0 |
| `pointMass.prob` (def-field) | 4 | 0 | 0 |
| `recordState` (def) | 0 | 0 | 1 |
| `record_is_diagonal` (theorem) | 1 | 0 | 4 |
| `shannonEntropy_pointMass` (theorem) | 2 | 0 | 0 |
| `shannonEntropy` (def) | 0 | 1 | 1 |
| `symm_dotProduct_mulVec_comm` (theorem) | 2 | 0 | 0 |
| `symm_eq_smul_minkowski_of_null_vanish` (theorem) | 12 | 0 | 0 |
| `symm_quad_add` (theorem) | 8 | 0 | 0 |
| `symm_quad_smul` (theorem) | 4 | 0 | 0 |
| `symm_quad_three` (theorem) | 33 | 0 | 0 |
| `symm_quad_two` (theorem) | 16 | 0 | 0 |
| `waste_eq` (theorem) | 3 | 0 | 1 |
| `waste_nonneg` (theorem) | 3 | 0 | 0 |
| `waste` (def) | 2 | 0 | 0 |

## Survivors

Each is a change of a statement that every proof in the targets still accepts. A dropped hypothesis or field is unused there. A tightened conclusion, a turned relation or `↔` made `∧` means the statement says less than is proved. A loosened conclusion or a tightened premise is expected to survive.

- **drop-field** `SpacetimeHorizonField.η_pos` (Horizon.lean:252): remove `η_pos : 0 < η`
- **drop-field** `SpacetimeHorizonField.ħ_pos` (Horizon.lean:254): remove `ħ_pos : 0 < ħ`
- **drop-field** `SpacetimeHorizonField.c` (Horizon.lean:255): remove `c : ℝ`
- **drop-field** `SpacetimeHorizonField.c_pos` (Horizon.lean:256): remove `c_pos : 0 < c`
- **drop-field** `SpacetimeHorizonField.horizon_c` (Horizon.lean:262): remove `horizon_c : ∀ x : M, (horizon x).c = c`
- **quant** `SpacetimeHorizonField.horizon_c` (Horizon.lean:262): `∀` → `∃`
  `horizon_c : ∀ x : M, (horizon x).c = c`
- **rel** `SpacetimeHorizonField.η_pos` (Horizon.lean:252): `<` → `≤`
  `η_pos : 0 < η`
- **rel** `SpacetimeHorizonField.η_pos` (Horizon.lean:252): `<` → `>`
  `η_pos : 0 < η`
- **rel** `SpacetimeHorizonField.ħ_pos` (Horizon.lean:254): `<` → `>`
  `ħ_pos : 0 < ħ`
- **rel** `SpacetimeHorizonField.ħ_pos` (Horizon.lean:254): `<` → `≤`
  `ħ_pos : 0 < ħ`
- **rel** `SpacetimeHorizonField.c_pos` (Horizon.lean:256): `<` → `≤`
  `c_pos : 0 < c`
- **rel** `SpacetimeHorizonField.c_pos` (Horizon.lean:256): `<` → `>`
  `c_pos : 0 < c`
- **eq** `SpacetimeHorizonField.horizon_c` (Horizon.lean:262): `=` → `≠`
  `horizon_c : ∀ x : M, (horizon x).c = c`
- **num** `SpacetimeHorizonField.η_pos` (Horizon.lean:252): `0` → `1`
  `η_pos : 0 < η`
- **num** `SpacetimeHorizonField.ħ_pos` (Horizon.lean:254): `0` → `1`
  `ħ_pos : 0 < ħ`
- **num** `SpacetimeHorizonField.c_pos` (Horizon.lean:256): `0` → `1`
  `c_pos : 0 < c`
- **arith** `minkowskiTrace` (Horizon.lean:23): `*` → `+`
  `(minkowskiMatrix d * A).trace`
- **neg** `shannonEntropy` (Heat.lean:32): `-` → `(nothing)`
  `-∑ x, p.prob x * Real.log (p.prob x)`
