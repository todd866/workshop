import DimensionalUnification.Hangs.RecordCone
import DimensionalUnification.Hangs.Cut

/-!
# What a world like ours has to have

The author (23 December 2026): "if you have an infinite substrate, then anything can happen. And for that anything to look anything like it looks like
here, then certain things have to happen. … you're not going to derive this stuff. It's like a computer program."

So this file does not derive the inputs from the whole. It takes a feature of our world and asks which inputs it needs.

**Einstein's equation.** At each horizon let a change of the wave bring a view some energy, under a cap `η × area` on its entropy. There are three
statements: the energy that the view gains is the energy that crosses; the room left under the cap has no slope at the vacuum; Einstein's equation
holds.
* `Spacetime.any_two_give_the_third`: **any two of them give the third.** So where Einstein's equation holds, the first two stand or fall
  together.
* `Change.stationary_iff`: the vacuum does not have to leave the *least* room. No slope is what is needed, and a least value is one way to have none.
* `Spacetime.temperature_times_cap`: let the view have any temperature, let the cap go by anything, and let all three statements hold. **Then the
  temperature times the change of the cap is `κ δA / 8πG`, and there is no `ħ` in it.** So Einstein's equation fixes the product and leaves the
  split free. `Spacetime.area_and_temperature`: at the horizon's temperature the cap has to go by area. If it goes by area, the temperature has to be
  the horizon's, wherever something crosses.
* `Spacetime.einstein_iff_proportional`: nor does the gain have to equal what crosses. It may be any fixed multiple `r` of it, the same at every
  horizon. Then `G` is `r` times as large. **So the one constant is free, and that it is the same everywhere is not.**

**Coupling.** Two sides of a cut are *uncoupled* in a change of the wave if each side changes by itself (`Apart`).
* `entropy_apart`: then the entropy of what is seen does not change, whatever the two sides already shared. So no record is made and none is lost.
* `Change.uncoupled_gains_nothing`: to first order such a change brings a view no energy.
* `Spacetime.uncoupled_is_empty`: let views gain what crosses, and let Einstein's equation hold. **Then with no coupling across any horizon, no energy
  crosses one and no area changes.** For matter to gravitate at all, something has to couple. Which coupling is not settled: Einstein's equation sees
  only the energy that it brings (`holds_iff`).

**Light.** Let an interval not distinguish a phase from its reverse.
* `light_iff`: a direction of the record has a light-like displacement exactly when its sign is opposite to that of the count.
* `exists_extent_iff`: then there is exactly one set of extents for which a full turn is light-like in every direction. **So that a full turn is
  light-like is a choice of units, and what is needed is the sign**: the count is the one direction of time.

**How this is meant.** An input that is needed belongs to any program that gives a world like this one. An input that is not needed is a choice, and
another program could make it otherwise. Synchronisation is of the second kind for gravity: `Expanding.gravity_holds` has records without it.

**What is known already.** `κ δA / 8πG` is the first law of black hole mechanics (Bardeen, Carter and Hawking 1973). That the
entropy of one side is unchanged when each side evolves by itself is standard. That the first two statements give Einstein's equation is Jacobson's
argument (2015).

**What is taken.** For Einstein's equation, all that `Cut` takes: a view with finitely many levels, thermal at the vacuum, a cap that goes by area,
and conserved matter. For light, that the interval is quadratic.

**Not shown.** That a world like ours needs a view to be in a thermal state, or needs any cap on it. Why anything couples: the shared modes of
`Bind` and `SharedModes` are one way to couple two systems, and are not used here.
-/

namespace DimensionalUnification.Cut

open Matrix Finset Filter Topology
open DimensionalUnification.S3

noncomputable section

namespace Change

variable {b : ThermalBath} (X : Change b)

/-- **THEOREM** (no slope is what is needed). The room left has no slope at the vacuum exactly when the balance is exact. -/
theorem stationary_iff {cap : ℝ → ℝ} {Q A : ℝ} (hQ : HasDerivAt X.energy Q 0) (hA : HasDerivAt cap A 0) :
    HasDerivAt (X.room cap) 0 0 ↔ Q = b.kT * A := by
  have h : HasDerivAt (X.room cap) (A - Q / b.kT) 0 := hA.sub (X.first_law hQ)
  have e : A - Q / b.kT = 0 ↔ Q = b.kT * A := by rw [sub_eq_zero, eq_div_iff b.hkT.ne', mul_comm, eq_comm]
  rw [← e]
  exact ⟨fun h0 => h.unique h0, fun h0 => h0 ▸ h⟩

end Change

/-! ## Coupling -/

variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype B] [DecidableEq B]

/-- **Each side changes by itself**: a unitary on the side that is seen, and an isometry on the side that is not. -/
def Apart (ψ φ : B → H) : Prop :=
  ∃ U ∈ unitaryGroup B ℂ, ∃ V : H →ₗᵢ[ℂ] H, ∀ i, φ i = ∑ j, U i j • V (ψ j)

omit [DecidableEq B] in
theorem seen_apart {ψ φ : B → H} {U : Matrix B B ℂ} {V : H →ₗᵢ[ℂ] H} (h : ∀ i, φ i = ∑ j, U i j • V (ψ j)) :
    seen φ = U * seen ψ * star U := by
  ext i j
  rw [seen_apply, h, h, sum_inner, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_sum, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_smul_left, inner_smul_right, V.inner_map_map, seen_apply, star_apply, Complex.star_def]
  ring

/-- **THEOREM** (nothing coupled, nothing recorded). If each side changes by itself, the entropy of what is seen stays as it was. -/
theorem entropy_apart {ψ φ : B → H} (h : Apart ψ φ) (h1 : (seen ψ).IsHermitian) (h2 : (seen φ).IsHermitian) :
    entropy h2 = entropy h1 := by
  obtain ⟨U, hU, V, h⟩ := h
  have hc : (seen φ).charpoly = (seen ψ).charpoly := by
    rw [seen_apart h, Matrix.mul_assoc, charpoly_mul_comm, Matrix.mul_assoc, mem_unitaryGroup_iff'.1 hU, Matrix.mul_one]
  have hm : Multiset.map h2.eigenvalues univ.val = Multiset.map h1.eigenvalues univ.val := by
    have e := h2.roots_charpoly_eq_eigenvalues.symm.trans ((congrArg Polynomial.roots hc).trans h1.roots_charpoly_eq_eigenvalues)
    simpa [Multiset.map_map, Function.comp_def] using congrArg (Multiset.map Complex.re) e
  have hs := congrArg (fun s => (Multiset.map (fun x => x * Real.log x) s).sum) hm
  simp only [Multiset.map_map, Function.comp_def] at hs
  rw [entropy, entropy]
  exact congrArg Neg.neg hs

/-- **THEOREM** (an uncoupled change brings nothing). To first order a view gains no energy from it. -/
theorem Change.uncoupled_gains_nothing {b : ThermalBath} (X : Change b) (apart : ∀ᶠ x in 𝓝 0, Apart (X.wave 0) (X.wave x)) {Q : ℝ}
    (hQ : HasDerivAt X.energy Q 0) : Q = 0 := by
  have h : X.entropy =ᶠ[𝓝 0] fun _ => X.entropy 0 := apart.mono fun x hx => entropy_apart hx (X.view_herm 0) (X.view_herm x)
  have := (X.first_law hQ).unique ((hasDerivAt_const (0 : ℝ) (X.entropy 0)).congr_of_eventuallyEq h)
  exact (div_eq_zero_iff.1 this).resolve_right b.hkT.ne'

end

end DimensionalUnification.Cut

/-! ## Einstein's equation -/

namespace DimensionalUnification.Geometry.Spacetime

open DimensionalUnification.S3 DimensionalUnification.S6 DimensionalUnification.Chain DimensionalUnification.Cut

variable {d : ℕ} (S : Spacetime d) (K : Scales d)

/-- Einstein's equation, with one `Λ` and the strength `G`. -/
def EinsteinHolds (G : ℝ) : Prop :=
  ∃ Λ : ℝ, ∀ a b, einsteinTensor S.metric a b + C Λ * S.metric.g a b = C (8 * Real.pi * G) * S.T a b

theorem einsteinHolds_iff (hd : 3 ≤ d) :
    S.EinsteinHolds (newtonG K.ħ K.η) ↔ ∀ p k, IsNull k → S.heatAcross K p k = (S.bath K p).kT * S.areaEntropy K p k := by
  rw [EinsteinHolds, ← S.einstein_iff_cut K hd]
  exact forall_congr' fun p => forall_congr' fun k => imp_congr_right fun _ => holds_iff

variable {X : ∀ p, Vec d → Change (S.bath K p)} {cap : Vec d → Vec d → ℝ → ℝ} {Q : Vec d → Vec d → ℝ}

/-- **THEOREM** (any two give the third). At each null crossing a change of the wave brings a view the energy `Q`, while the cap changes with the
area. (1) `Q` is what crosses. (2) The room left has no slope at the vacuum. (3) Einstein's equation holds. -/
theorem any_two_give_the_third (hd : 3 ≤ d) (hQ : ∀ p k, IsNull k → HasDerivAt (X p k).energy (Q p k) 0)
    (hA : ∀ p k, IsNull k → HasDerivAt (cap p k) (S.areaEntropy K p k) 0) :
    let gain := ∀ p k, IsNull k → Q p k = S.heatAcross K p k
    let still := ∀ p k, IsNull k → HasDerivAt ((X p k).room (cap p k)) 0 0
    let einstein := S.EinsteinHolds (newtonG K.ħ K.η)
    (gain → still → einstein) ∧ (still → einstein → gain) ∧ (einstein → gain → still) := by
  intro gain still einstein
  have hs : still ↔ ∀ p k, IsNull k → Q p k = (S.bath K p).kT * S.areaEntropy K p k :=
    forall_congr' fun p => forall_congr' fun k => forall_congr' fun hk => (X p k).stationary_iff (hQ p k hk) (hA p k hk)
  have he : einstein ↔ _ := S.einsteinHolds_iff K hd
  rw [hs, he]
  exact ⟨fun g s p k hk => (g p k hk).symm.trans (s p k hk), fun s e p k hk => (s p k hk).trans (e p k hk).symm,
    fun e g p k hk => (g p k hk).trans (e p k hk)⟩

/-- **THEOREM** (Einstein's equation fixes only a product). Start from a view at any temperature, under a cap that changes by any amount `A`,
whatever it goes by. Let the view gain what crosses, let the room have no slope at the vacuum, and let Einstein's equation hold. Then the temperature
times `A` is `κ δA / 8πG`, with `δA` the area gained. There is no `ħ` in it. -/
theorem temperature_times_cap (hd : 3 ≤ d) {p k : Vec d} (hk : IsNull k) {b : ThermalBath} (Y : Change b) {lim : ℝ → ℝ} {A : ℝ}
    (hQ : HasDerivAt Y.energy (S.heatAcross K p k) 0) (hA : HasDerivAt lim A 0) (still : HasDerivAt (Y.room lim) 0 0)
    (he : S.EinsteinHolds (newtonG K.ħ K.η)) : b.kT * A = K.κ p / (8 * Real.pi * newtonG K.ħ K.η) * S.deltaA K.c p k := by
  have := K.η_pos.ne'
  have := K.ħ_pos.ne'
  have := Real.pi_pos.ne'
  rw [← (Y.stationary_iff hQ hA).1 still, (S.einsteinHolds_iff K hd).1 he p k hk]
  change K.ħ * K.κ p / (2 * Real.pi) * (K.η * S.deltaA K.c p k) = K.κ p / (8 * Real.pi * (1 / (4 * K.ħ * K.η))) * S.deltaA K.c p k
  field_simp
  ring

/-- **THEOREM** (so each settles the other). At the horizon's temperature the cap goes by `η × area`. If it goes by that, and something crosses, the
temperature is the horizon's. -/
theorem area_and_temperature (hd : 3 ≤ d) {p k : Vec d} (hk : IsNull k) {b : ThermalBath} (Y : Change b) {lim : ℝ → ℝ} {A : ℝ}
    (hQ : HasDerivAt Y.energy (S.heatAcross K p k) 0) (hA : HasDerivAt lim A 0) (still : HasDerivAt (Y.room lim) 0 0)
    (he : S.EinsteinHolds (newtonG K.ħ K.η)) :
    (b.kT = (S.bath K p).kT → A = S.areaEntropy K p k) ∧
      (A = S.areaEntropy K p k → S.heatAcross K p k ≠ 0 → b.kT = (S.bath K p).kT) := by
  have h1 := (Y.stationary_iff hQ hA).1 still
  have h2 := (S.einsteinHolds_iff K hd).1 he p k hk
  refine ⟨fun h => ?_, fun h h0 => ?_⟩
  · rw [h1, h] at h2
    exact mul_left_cancel₀ (S.bath K p).hkT.ne' h2
  · rw [h1, h] at h2
    refine mul_right_cancel₀ (fun h3 => h0 ?_) h2
    rw [h1, h, h3, mul_zero]

/-- **THEOREM** (one constant is free). Let a view gain `r` times what crosses, with one `r` for every horizon. Then the room has no slope at any
vacuum exactly when Einstein's equation holds with `r` times the strength. -/
theorem einstein_iff_proportional (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r)
    (hQ : ∀ p k, IsNull k → HasDerivAt (X p k).energy (r * S.heatAcross K p k) 0)
    (hA : ∀ p k, IsNull k → HasDerivAt (cap p k) (S.areaEntropy K p k) 0) :
    (∀ p k, IsNull k → HasDerivAt ((X p k).room (cap p k)) 0 0) ↔ S.EinsteinHolds (r * newtonG K.ħ K.η) := by
  let K' : Scales d := { K with η := K.η / r, η_pos := div_pos K.η_pos hr }
  have hG : r * newtonG K.ħ K.η = newtonG K'.ħ K'.η := by
    have := K.η_pos.ne'
    have := K.ħ_pos.ne'
    change r * (1 / (4 * K.ħ * K.η)) = 1 / (4 * K.ħ * (K.η / r))
    field_simp
  rw [hG, S.einsteinHolds_iff K' hd]
  refine forall_congr' fun p => forall_congr' fun k => forall_congr' fun hk => ?_
  rw [(X p k).stationary_iff (hQ p k hk) (hA p k hk)]
  change r * S.heatAcross K p k = (S.bath K p).kT * (K.η * S.deltaA K.c p k) ↔
    S.heatAcross K p k = (S.bath K p).kT * (K.η / r * S.deltaA K.c p k)
  rw [show (S.bath K p).kT * (K.η / r * S.deltaA K.c p k) = (S.bath K p).kT * (K.η * S.deltaA K.c p k) / r by ring,
    eq_div_iff hr.ne', mul_comm r]

/-- **THEOREM** (with nothing coupled there is no gravity). Let each side of every horizon change by itself, let the views gain what crosses, and let
Einstein's equation hold. Then nothing crosses any horizon, and no horizon's area changes. -/
theorem uncoupled_is_empty (hd : 3 ≤ d) (hQ : ∀ p k, IsNull k → HasDerivAt (X p k).energy (S.heatAcross K p k) 0)
    (apart : ∀ p k, IsNull k → ∀ᶠ x in nhds 0, Apart ((X p k).wave 0) ((X p k).wave x)) (he : S.EinsteinHolds (newtonG K.ħ K.η))
    (p k : Vec d) (hk : IsNull k) : S.heatAcross K p k = 0 ∧ S.areaEntropy K p k = 0 := by
  have h0 := (X p k).uncoupled_gains_nothing (apart p k hk) (hQ p k hk)
  have h1 := (S.einsteinHolds_iff K hd).1 he p k hk
  rw [h0] at h1
  exact ⟨h0, (mul_eq_zero.1 h1.symm).resolve_left (S.bath K p).hkT.ne'⟩

end DimensionalUnification.Geometry.Spacetime

/-! ## Light -/

namespace DimensionalUnification.RecordCone

open Matrix

variable {m : ℕ} {T : ℝ} {g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (symm : g.IsSymm)
  (blind : ∀ (X : Fin m) v, quad g (Function.update v X.succ (-v X.succ)) = quad g v)

include symm blind

theorem quad_turn (L : Fin m → ℝ) (X : Fin m) : quad g (turn T L X) = T ^ 2 * g 0 0 + L X ^ 2 * g X.succ X.succ := by
  rw [turn, quad_pair symm, off_diag_of_blind symm blind (Fin.succ_ne_zero X).symm]
  ring

/-- **THEOREM** (light needs opposite signs). A direction of the record has a light-like displacement, with the count passing, exactly when its sign
is opposite to that of the count. -/
theorem light_iff (hT : T ≠ 0) (h0 : g 0 0 ≠ 0) (X : Fin m) :
    (∃ l : ℝ, quad g (turn T (fun _ => l) X) = 0) ↔ g 0 0 * g X.succ X.succ < 0 := by
  simp only [quad_turn symm blind]
  have hp : 0 < T ^ 2 * g 0 0 ^ 2 := by positivity
  constructor
  · rintro ⟨l, h⟩
    have e : l ^ 2 * (g 0 0 * g X.succ X.succ) = -(T ^ 2 * g 0 0 ^ 2) := by linear_combination g 0 0 * h
    by_contra hn
    nlinarith [mul_nonneg (sq_nonneg l) (not_lt.1 hn)]
  · intro h
    have h1 : g X.succ X.succ ≠ 0 := fun e => by rw [e, mul_zero] at h; exact lt_irrefl _ h
    have h2 : 0 ≤ -(T ^ 2 * g 0 0) / g X.succ X.succ := by
      rw [show -(T ^ 2 * g 0 0) / g X.succ X.succ = T ^ 2 * -(g 0 0 * g X.succ X.succ) / g X.succ X.succ ^ 2 by field_simp]
      exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _)
    refine ⟨√(-(T ^ 2 * g 0 0) / g X.succ X.succ), ?_⟩
    rw [Real.sq_sqrt h2]
    field_simp
    ring

/-- **THEOREM** (a full turn is light-like by a choice of units). With the count time-like, there is exactly one set of extents for which a full turn
is light-like in every direction, if every direction is space-like, and otherwise none. -/
theorem exists_extent_iff (hT : 0 < T) (h0 : g 0 0 < 0) :
    (∃! L : Fin m → ℝ, (∀ X, 0 < L X) ∧ RecordInterval T L g) ↔ ∀ X : Fin m, 0 < g X.succ X.succ := by
  constructor
  · rintro ⟨L, ⟨-, h⟩, -⟩ X
    have := (light_iff symm blind hT.ne' h0.ne X).1 ⟨L X, (quad_turn symm blind _ X).trans ((quad_turn symm blind L X).symm.trans (h.light X))⟩
    exact pos_of_mul_neg_right this h0.le
  · intro h
    have hp : ∀ X : Fin m, 0 < -(T ^ 2 * g 0 0) / g X.succ X.succ := fun X =>
      div_pos (by nlinarith [mul_pos (pow_pos hT 2) (neg_pos.2 h0)]) (h X)
    refine ⟨fun X => √(-(T ^ 2 * g 0 0) / g X.succ X.succ), ⟨fun X => Real.sqrt_pos.2 (hp X), symm, blind, fun X => ?_⟩, ?_⟩
    · rw [quad_turn symm blind, Real.sq_sqrt (hp X).le, div_mul_cancel₀ _ (h X).ne']
      ring
    · rintro L ⟨hL, hI⟩
      funext X
      have e := hI.light X
      rw [quad_turn symm blind] at e
      rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (hp X).le (hL X).le]
      exact (div_eq_iff (h X).ne').2 (by linarith)

end DimensionalUnification.RecordCone

#print axioms DimensionalUnification.Cut.Change.stationary_iff
#print axioms DimensionalUnification.Cut.entropy_apart
#print axioms DimensionalUnification.Cut.Change.uncoupled_gains_nothing
#print axioms DimensionalUnification.Geometry.Spacetime.any_two_give_the_third
#print axioms DimensionalUnification.Geometry.Spacetime.temperature_times_cap
#print axioms DimensionalUnification.Geometry.Spacetime.area_and_temperature
#print axioms DimensionalUnification.Geometry.Spacetime.einstein_iff_proportional
#print axioms DimensionalUnification.Geometry.Spacetime.uncoupled_is_empty
#print axioms DimensionalUnification.RecordCone.light_iff
#print axioms DimensionalUnification.RecordCone.exists_extent_iff
