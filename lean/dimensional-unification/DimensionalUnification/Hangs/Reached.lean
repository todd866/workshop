import DimensionalUnification.Hangs.Cut

/-!
# When the vacuum fills the cap, it leaves the least room

`Cut.Holds` assumes that the vacuum leaves the least room under the cap on what a view can hold: a small change of the wave, in either
direction, never leaves less room than the vacuum does. This file splits that into two parts, each about the vacuum and the cap
alone, and asks what is left when the second holds only nearly.

* `least_room_of_fills`: the cap bounds the entropy of every view near the vacuum, and the vacuum's view **fills** it. Then the vacuum
  leaves the least room, because room is never negative and the vacuum has none. `holds_of_fills` gives `Cut.Holds`, and so the exact
  balance `Q = kT · A`.
* `slope_zero_of_nearly`: the vacuum need not fill the cap. Take views of the same crossing whose room at the vacuum goes to zero, and
  whose room stays within `C x²` of its tangent for one `C`. Then the slope of the room is zero, exactly. The slack need not shrink
  faster than the change of the wave: any slack that goes to zero will do, and for one view the error in the slope is at most
  `2 √(C ε)` (`abs_slope_le_sqrt`).
* `balance_of_nearly_fills`: so the balance is exact for such a family, with no view filling its cap.
* `slope_nonneg_of_nearly_ahead`: if the wave may change in one direction only, only one side follows: `Q ≤ kT · A`.

What is not shown here is that the vacuum does fill the cap, or nearly. That is a statement about the cap at the vacuum alone, and
not about how the cap changes: compare the input of `Cut.Holds`, which asks for a least value along every change.
-/

namespace DimensionalUnification.Reached

open Filter Topology DimensionalUnification.S3 DimensionalUnification.Cut

noncomputable section

/-! ## The vacuum fills the cap -/

section Fills

variable {b : ThermalBath} (X : Change b)

/-- **The cap bounds the view, and the vacuum fills it.** -/
def Fills (cap : ℝ → ℝ) : Prop := (∀ᶠ x in 𝓝 0, X.entropy x ≤ cap x) ∧ X.entropy 0 = cap 0

theorem room_nonneg {cap : ℝ → ℝ} {x : ℝ} (h : X.entropy x ≤ cap x) : 0 ≤ X.room cap x := by
  unfold Change.room; linarith

/-- **A view that fills the cap leaves the least room.** -/
theorem least_room_of_fills {cap : ℝ → ℝ} (h : Fills X cap) : ∀ᶠ x in 𝓝 0, X.room cap 0 ≤ X.room cap x := by
  have h0 : X.room cap 0 = 0 := by unfold Change.room; rw [h.2]; ring
  filter_upwards [h.1] with x hx
  rw [h0]
  exact room_nonneg X hx

/-- **The vacuum fills the cap, so the balance holds.** -/
theorem holds_of_fills {cap : ℝ → ℝ} {Q A : ℝ} (hQ : HasDerivAt X.energy Q 0) (hA : HasDerivAt cap A 0) (h : Fills X cap) :
    Holds b Q A :=
  ⟨X, cap, hQ, hA, h.1, least_room_of_fills X h⟩

theorem balance_of_fills {cap : ℝ → ℝ} {Q A : ℝ} (hQ : HasDerivAt X.energy Q 0) (hA : HasDerivAt cap A 0) (h : Fills X cap) :
    Q = b.kT * A :=
  holds_iff.mp (holds_of_fills X hQ hA h)

/-- **The slope of the room** is the change of the cap less the energy over the temperature. -/
theorem room_hasDerivAt {cap : ℝ → ℝ} {Q A : ℝ} (hQ : HasDerivAt X.energy Q 0) (hA : HasDerivAt cap A 0) :
    HasDerivAt (X.room cap) (A - Q / b.kT) 0 :=
  hA.sub (X.first_law hQ)

/-- **The premise is not empty.** When the balance is exact, some view fills a cap that changes by `A`. -/
theorem exists_fills {Q A : ℝ} (h : Q = b.kT * A) :
    ∃ (X : Change b) (cap : ℝ → ℝ), HasDerivAt X.energy Q 0 ∧ HasDerivAt cap A 0 ∧ Fills X cap := by
  obtain ⟨X, cap, hQ, hA, under, least⟩ := exists_unreached h
  refine ⟨X, fun x => cap x - X.room cap 0, hQ, by simpa using hA.sub_const (X.room cap 0), ?_, ?_⟩
  · refine Eventually.of_forall fun x => ?_
    have := least x
    unfold Change.room at this ⊢
    linarith
  · unfold Change.room; ring

/-- **Filling says no more than the balance.** Some view fills some cap that changes by `A` exactly when `Q = kT · A`. So `Fills` is
`Cut.Holds` in another form, and removes nothing by itself: what would remove it is a cap fixed in advance, not chosen for the view. -/
theorem fills_iff {Q A : ℝ} :
    (∃ (X : Change b) (cap : ℝ → ℝ), HasDerivAt X.energy Q 0 ∧ HasDerivAt cap A 0 ∧ Fills X cap) ↔ Q = b.kT * A :=
  ⟨fun ⟨X, _, hQ, hA, h⟩ => balance_of_fills X hQ hA h, exists_fills⟩

end Fills

/-! ## Nearly filled -/

section Nearly

/-- **One view.** If room is never negative, is at most `ε` at the vacuum, and stays within `C x²` of its tangent of slope `D`, then
`|D| t ≤ ε + C t²` at every `t` within reach. -/
theorem abs_slope_mul_le {f : ℝ → ℝ} {D C ε r t : ℝ} (nonneg : ∀ x, |x| ≤ r → 0 ≤ f x) (near : f 0 ≤ ε)
    (curv : ∀ x, |x| ≤ r → f x ≤ f 0 + D * x + C * x ^ 2) (ht : 0 ≤ t) (htr : t ≤ r) :
    |D| * t ≤ ε + C * t ^ 2 := by
  have hp : |t| ≤ r := by rwa [abs_of_nonneg ht]
  have hm : |-t| ≤ r := by rwa [abs_neg, abs_of_nonneg ht]
  have a := nonneg t hp
  have b := curv t hp
  have c := nonneg (-t) hm
  have d := curv (-t) hm
  have e : (-t) ^ 2 = t ^ 2 := by ring
  rw [e] at d
  have h1 : D * t ≤ ε + C * t ^ 2 := by linarith
  have h2 : -(D * t) ≤ ε + C * t ^ 2 := by linarith
  calc |D| * t = |D * t| := by rw [abs_mul, abs_of_nonneg ht]
    _ ≤ ε + C * t ^ 2 := abs_le.mpr ⟨by linarith, h1⟩

/-- **For one view, the slope is at most `2 √(C ε)`.** -/
theorem abs_slope_le_sqrt {f : ℝ → ℝ} {D C ε r : ℝ} (hC : 0 < C) (hε : 0 < ε) (hr : 0 ≤ r) (reach : ε ≤ C * r ^ 2)
    (nonneg : ∀ x, |x| ≤ r → 0 ≤ f x) (near : f 0 ≤ ε) (curv : ∀ x, |x| ≤ r → f x ≤ f 0 + D * x + C * x ^ 2) :
    |D| ≤ 2 * Real.sqrt (C * ε) := by
  set t := Real.sqrt (ε / C) with htdef
  have htpos : 0 < t := Real.sqrt_pos.mpr (div_pos hε hC)
  have ht2 : t ^ 2 = ε / C := Real.sq_sqrt (div_nonneg hε.le hC.le)
  have htr : t ≤ r := by
    rw [htdef]
    apply Real.sqrt_le_iff.mpr
    refine ⟨hr, ?_⟩
    rw [div_le_iff₀ hC]
    nlinarith
  have key := abs_slope_mul_le nonneg near curv htpos.le htr
  have hε' : ε = C * t ^ 2 := by rw [ht2]; field_simp
  have hCt : C * t = Real.sqrt (C * ε) := by
    rw [hε', ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC.le, Real.sqrt_sq htpos.le]
  rw [← hCt]
  have : |D| * t ≤ 2 * (C * t) * t := by nlinarith
  exact le_of_mul_le_mul_right (by nlinarith) htpos

/-- **Slack that goes to zero leaves no slope.** Views `f n` of one crossing, each with room never negative, room at the vacuum at most
`ε n` with `ε n → 0`, and within `C x²` of the tangent of slope `D` for one `C` and one reach `r > 0`. Then `D = 0`. -/
theorem slope_zero_of_nearly {f : ℕ → ℝ → ℝ} {D C r : ℝ} {ε : ℕ → ℝ} (hr : 0 < r) (hε : Tendsto ε atTop (𝓝 0))
    (nonneg : ∀ n x, |x| ≤ r → 0 ≤ f n x) (near : ∀ n, f n 0 ≤ ε n)
    (curv : ∀ n x, |x| ≤ r → f n x ≤ f n 0 + D * x + C * x ^ 2) : D = 0 := by
  have bound : ∀ t, 0 < t → t ≤ r → |D| * t ≤ C * t ^ 2 := fun t ht htr => by
    have lim : Tendsto (fun n => ε n + C * t ^ 2) atTop (𝓝 (0 + C * t ^ 2)) := hε.add_const _
    rw [zero_add] at lim
    exact ge_of_tendsto' lim fun n => abs_slope_mul_le (nonneg n) (near n) (curv n) ht.le htr
  by_contra hD
  have hDpos : 0 < |D| := abs_pos.mpr hD
  set t := min r (|D| / (2 * (|C| + 1))) with htdef
  have hden : 0 < 2 * (|C| + 1) := by positivity
  have ht : 0 < t := lt_min hr (div_pos hDpos hden)
  have h1 := bound t ht (min_le_left _ _)
  have h2 : t * (2 * (|C| + 1)) ≤ |D| := (le_div_iff₀ hden).mp (min_le_right _ _)
  have h3 : C * t ^ 2 ≤ |C| * t ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg t)
  nlinarith [abs_nonneg C]

/-- **One direction gives one side.** If the wave may change only forwards, the slope is not negative. -/
theorem slope_nonneg_of_nearly_ahead {f : ℕ → ℝ → ℝ} {D C r : ℝ} {ε : ℕ → ℝ} (hr : 0 < r) (hε : Tendsto ε atTop (𝓝 0))
    (nonneg : ∀ n x, 0 ≤ x → x ≤ r → 0 ≤ f n x) (near : ∀ n, f n 0 ≤ ε n)
    (curv : ∀ n x, 0 ≤ x → x ≤ r → f n x ≤ f n 0 + D * x + C * x ^ 2) : 0 ≤ D := by
  have bound : ∀ t, 0 < t → t ≤ r → -D * t ≤ C * t ^ 2 := fun t ht htr => by
    have lim : Tendsto (fun n => ε n + C * t ^ 2) atTop (𝓝 (0 + C * t ^ 2)) := hε.add_const _
    rw [zero_add] at lim
    refine ge_of_tendsto' lim fun n => ?_
    have a := nonneg n t ht.le htr
    have b := curv n t ht.le htr
    have c := near n
    nlinarith
  by_contra hD
  push Not at hD
  set t := min r (-D / (2 * (|C| + 1))) with htdef
  have hden : 0 < 2 * (|C| + 1) := by positivity
  have ht : 0 < t := lt_min hr (div_pos (by linarith) hden)
  have h1 := bound t ht (min_le_left _ _)
  have h2 : t * (2 * (|C| + 1)) ≤ -D := (le_div_iff₀ hden).mp (min_le_right _ _)
  have h3 : C * t ^ 2 ≤ |C| * t ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg t)
  nlinarith [abs_nonneg C]

/-- **The premises of `slope_zero_of_nearly` hold together**, for any slack that goes to zero. -/
theorem nearly_witness {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (C : ℝ) (hC : 0 ≤ C) :
    ∀ n x, 0 ≤ ε n + C * x ^ 2 ∧ (ε n + C * x ^ 2 ≤ (ε n + C * 0 ^ 2) + 0 * x + C * x ^ 2) := fun n x =>
  ⟨by have := hε n; positivity, by simp⟩

/-- **One curvature bound is needed.** Without it any slope fits: with slack `ε > 0`, the room `ε + D x + D² x² / (4 ε)` is never
negative, is `ε` at the vacuum, and has slope `D`, whatever `D` is. Its curvature `D² / (4 ε)` grows without bound as `ε` goes to
zero. -/
theorem any_slope_without_one_curvature (D : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 ≤ ε + D * x + D ^ 2 / (4 * ε) * x ^ 2 := by
  have h : ε + D * x + D ^ 2 / (4 * ε) * x ^ 2 = (2 * ε + D * x) ^ 2 / (4 * ε) := by field_simp; ring
  rw [h]
  positivity

/-! ## The balance from views that nearly fill the cap -/

variable {b : ThermalBath}

/-- **The balance is exact, though no view fills its cap.** Views `X n` of one crossing bring the energy `Q`, under caps that change
by `A`. Each cap bounds its view within the reach `r`; the room at the vacuum goes to zero; and the room stays within `C x²` of its
tangent, whose slope is `A - Q / kT` (`room_hasDerivAt`). Then `Q = kT · A`. -/
theorem balance_of_nearly_fills (X : ℕ → Change b) (cap : ℕ → ℝ → ℝ) {Q A C r : ℝ} {ε : ℕ → ℝ} (hr : 0 < r)
    (hQ : ∀ n, HasDerivAt (X n).energy Q 0) (hA : ∀ n, HasDerivAt (cap n) A 0) (hε : Tendsto ε atTop (𝓝 0))
    (under : ∀ n x, |x| ≤ r → (X n).entropy x ≤ cap n x) (near : ∀ n, (X n).room (cap n) 0 ≤ ε n)
    (curv : ∀ n x, |x| ≤ r →
      (X n).room (cap n) x ≤ (X n).room (cap n) 0 + deriv ((X n).room (cap n)) 0 * x + C * x ^ 2) :
    Q = b.kT * A := by
  have slope : ∀ n, deriv ((X n).room (cap n)) 0 = A - Q / b.kT := fun n => (room_hasDerivAt (X n) (hQ n) (hA n)).deriv
  have h := slope_zero_of_nearly (f := fun n => (X n).room (cap n)) (D := A - Q / b.kT) (C := C) hr hε
    (fun n x hx => room_nonneg (X n) (under n x hx)) near (fun n x hx => by rw [← slope n]; exact curv n x hx)
  have := b.hkT.ne'
  field_simp at h
  linarith

/-- **With the wave changing forwards only**, views that nearly fill the cap give one side: `Q ≤ kT · A`. -/
theorem le_of_nearly_fills_ahead (X : ℕ → Change b) (cap : ℕ → ℝ → ℝ) {Q A C r : ℝ} {ε : ℕ → ℝ} (hr : 0 < r)
    (hQ : ∀ n, HasDerivAt (X n).energy Q 0) (hA : ∀ n, HasDerivAt (cap n) A 0) (hε : Tendsto ε atTop (𝓝 0))
    (under : ∀ n x, 0 ≤ x → x ≤ r → (X n).entropy x ≤ cap n x) (near : ∀ n, (X n).room (cap n) 0 ≤ ε n)
    (curv : ∀ n x, 0 ≤ x → x ≤ r →
      (X n).room (cap n) x ≤ (X n).room (cap n) 0 + deriv ((X n).room (cap n)) 0 * x + C * x ^ 2) :
    Q ≤ b.kT * A := by
  have slope : ∀ n, deriv ((X n).room (cap n)) 0 = A - Q / b.kT := fun n => (room_hasDerivAt (X n) (hQ n) (hA n)).deriv
  have h := slope_nonneg_of_nearly_ahead (f := fun n => (X n).room (cap n)) (D := A - Q / b.kT) (C := C) hr hε
    (fun n x h0 hx => room_nonneg (X n) (under n x h0 hx)) near
    (fun n x h0 hx => by rw [← slope n]; exact curv n x h0 hx)
  have hk := b.hkT
  rw [sub_nonneg, div_le_iff₀ hk] at h
  linarith

end Nearly

end

end DimensionalUnification.Reached

#print axioms DimensionalUnification.Reached.holds_of_fills
#print axioms DimensionalUnification.Reached.exists_fills
#print axioms DimensionalUnification.Reached.fills_iff
#print axioms DimensionalUnification.Reached.any_slope_without_one_curvature
#print axioms DimensionalUnification.Reached.abs_slope_le_sqrt
#print axioms DimensionalUnification.Reached.balance_of_nearly_fills
#print axioms DimensionalUnification.Reached.le_of_nearly_fills_ahead
