import Mathlib

/-! Output competition for a shear receiver. See SHEAR_RACE.md for the
mapping from random trace tests, and for physical and release assumptions. -/
namespace ShearRace
open Finset
noncomputable section

/-- x = d³ / m³. The cap grants no bonus for using specific phases. -/
def score (x loss : ℝ) := x * max 0 (1-loss)

/-- If an exact unit-score resident is matched, the error and width
are both forced. This uses the sample-count lower bound. -/
theorem equality {x loss : ℝ} (hn : 0 ≤ loss) (rank : x ≤ 1 + loss)
    (best : 1 ≤ score x loss) : x = 1 ∧ loss = 0 := by
  unfold score at best
  by_cases bad : 1 - loss ≤ 0
  · rw [max_eq_left bad, mul_zero] at best
    norm_num at best
  rw [max_eq_right (le_of_not_ge bad)] at best
  have h := mul_le_mul_of_nonneg_right rank (le_of_not_ge bad)
  have hz : loss = 0 := by nlinarith
  subst loss
  exact ⟨by linarith, rfl⟩

theorem proximity {x loss ε : ℝ} (hn : 0 ≤ loss) (rank : x ≤ 1 + loss)
    (he : ε < 1) (h : 1 - ε ≤ score x loss) :
    loss^2 ≤ ε ∧ 1-ε ≤ x ∧ (x-1)^2 ≤ ε := by
  unfold score at h
  by_cases bad : 1 - loss ≤ 0
  · rw [max_eq_left bad, mul_zero] at h
    linarith
  rw [max_eq_right (le_of_not_ge bad)] at h
  have hx : 0 < x := pos_of_mul_pos_left (show 0 < x * (1-loss) by linarith)
    (le_of_not_ge bad)
  have hu := mul_le_mul_of_nonneg_right rank (le_of_not_ge bad)
  have hv := mul_le_mul_of_nonneg_left rank hx.le
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Row energy inequality for H readings. The sum-of-squares hypothesis
comes from retaining just the diagonal in the row Gram norm. -/
theorem sample_floor {H : ℕ} (w : Fin H → ℝ) (mass : ∑ i, w i = 1)
    {D loss : ℝ} (hd : 0 ≤ D)
    (diag : D * ∑ i, (w i)^2 ≤ 1+loss) : D ≤ H * (1+loss) := by
  have hc : (∑ i, w i)^2 ≤ (H : ℝ) * ∑ i, (w i)^2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := w))
  rw [mass, one_pow] at hc
  nlinarith only [mul_le_mul_of_nonneg_left hc hd,
    mul_le_mul_of_nonneg_left diag (Nat.cast_nonneg (α := ℝ) H)]

/-- The unrestricted experiment allows arbitrary numbers of samples.
B is the number of frequency bins, and m^4 is the size target. -/
theorem sparse_cap {d m K B loss : ℝ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (visc : K ≤ 2*m^2) (bins : B ≤ 1 + 18*d*K) (hb : 0 ≤ B)
    (collision : d^3 ≤ 4*B*(1+loss)) (viable : loss < 1) : d^2 ≤ 296*m^2 := by
  have ha := mul_le_mul_of_nonneg_left visc (show 0 ≤ d by linarith)
  have hm2 : 1 ≤ m^2 := by nlinarith
  have h1 : 1 ≤ d*m^2 := one_le_mul_of_one_le_of_one_le hd hm2
  apply le_of_mul_le_mul_left _ (show 0 < d by linarith)
  nlinarith [mul_le_mul_of_nonneg_left viable.le hb]

theorem addresses {d b m : ℝ} (hd : 0 < d) (hm : 0 < m) (size : b*d=m^4)
    (lower : m ≤ d) (upper : d^2 ≤ 296*m^2) :
    m^9 / 18^3 ≤ b^3 ∧ b^3 ≤ m^9 := by
  have hp : 0 < b := pos_of_mul_pos_left (by rw [size]; positivity : 0 < b*d) hd.le
  have he : d ≤ 18*m := by nlinarith [sq_pos_of_pos hm]
  have h1 : m^3/18 ≤ b := by
    apply le_of_mul_le_mul_right _ hm
    nlinarith [mul_le_mul_of_nonneg_left he hp.le]
  have h2 : b ≤ m^3 := by
    apply le_of_mul_le_mul_right _ hm
    nlinarith [mul_le_mul_of_nonneg_left lower hp.le]
  constructor
  · simpa only [div_pow, ← pow_mul] using pow_le_pow_left₀ (by positivity) h1 3
  · simpa only [← pow_mul] using pow_le_pow_left₀ hp.le h2 3

def harmonic (z : ℂ) (m t : ℕ) := ∑ j ∈ range m, (z^t)^j

theorem vanishing {z : ℂ} {m t : ℕ} (hm : 2 ≤ m) :
    harmonic z m t = 0 ↔ z^(t*m) = 1 ∧ z^t ≠ 1 := by
  rw [pow_mul]
  unfold harmonic
  constructor
  · intro h
    have a := geom_sum_mul (z^t) m
    rw [h, zero_mul] at a
    refine ⟨by linear_combination -a, ?_⟩
    intro h1
    rw [h1] at h
    simp at h
    omega
  · rintro ⟨h, h1⟩
    exact (mul_eq_zero.mp ((geom_sum_mul (z^t) m).trans (sub_eq_zero.mpr h))).resolve_right
      (sub_ne_zero.mpr h1)

/-- Consecutive row lags 1,m,m² (among all the row orthogonality
conditions) require three different clocks. -/
theorem hierarchy {m : ℕ} (hm : 2 ≤ m) (z : Fin 3 → ℂ)
    (orth : ∀ t : ℕ, 0 < t → t < m^3 → (∏ i, harmonic (z i) m t) = 0) :
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (z i ^ m = 1 ∧ z i ≠ 1) ∧
      (z j ^ (m^2) = 1 ∧ z j ^ m ≠ 1) ∧
      (z k ^ (m^3) = 1 ∧ z k ^ (m^2) ≠ 1) := by
  have h0 : 0 < m := by omega
  have h1 : 1 < m^2 := by nlinarith
  have h2 : m^2 < m^3 := by nlinarith [Nat.mul_lt_mul_of_pos_left (show 1 < m by omega) (show 0 < m^2 by positivity)]
  obtain ⟨i, _, a⟩ := Finset.prod_eq_zero_iff.mp (orth 1 (by decide) (by omega))
  obtain ⟨j, _, b⟩ := Finset.prod_eq_zero_iff.mp (orth m h0 (by nlinarith))
  obtain ⟨k, _, c⟩ := Finset.prod_eq_zero_iff.mp (orth (m^2) (by positivity) h2)
  rw [vanishing hm, one_mul, pow_one] at a
  rw [vanishing hm, ← pow_two] at b
  rw [vanishing hm, ← pow_succ] at c
  refine ⟨i,j,k, ?_, ?_, ?_, a,b,c⟩
  · rintro rfl
    exact b.2 a.1
  · rintro rfl
    apply c.2
    rw [pow_two m, pow_mul, a.1, one_pow]
  · rintro rfl
    exact c.2 b.1

/-- Random probes. The channels can be trace monomials. Only their
second moments, not mutual independence of the monomials, are needed. -/
theorem power_test {ι Ω : Type*} [Fintype ι] [Fintype Ω] [DecidableEq ι]
    (p : Ω → ℂ) (X : ι → Ω → ℂ) (a : ι → ℂ)
    (joint : ∀ i j, ∑ s, p s * X i s * star (X j s) = if i = j then 1 else 0) :
    ∑ s, p s * (∑ i, a i * X i s) * star (∑ j, a j * X j s) =
      ∑ i, a i * star (a i) := by
  calc
    _ = ∑ s, ∑ i, ∑ j, a i * star (a j) * (p s * X i s * star (X j s)) := by
      apply sum_congr rfl
      intro s _
      rw [star_sum, Finset.mul_sum _ _ (p s), Finset.sum_mul]
      apply sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      rw [star_mul]
      ring
    _ = ∑ i, ∑ j, a i * star (a j) * (∑ s, p s * X i s * star (X j s)) := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp only [joint]
      simp

/-- At a saturated receiver, any one off-diagonal contribution r to the
row identity has to vanish. The hypothesis includes that contribution
on top of the diagonal, without assuming a zero loss. -/
theorem forced {H : ℕ} (w : Fin H → ℝ) (mass : ∑ i, w i = 1)
    {M D loss r : ℝ} (hm : 0 < M) (hd : 0 < D) (budget : (H : ℝ) ≤ M)
    (hn : 0 ≤ loss) (hr : 0 ≤ r) (row : D * ∑ i, (w i)^2 + r ≤ 1+loss)
    (best : 1 ≤ score (D/M) loss) :
    D = M ∧ (H:ℝ) = M ∧ loss = 0 ∧ r = 0 := by
  have a := sample_floor w mass hd.le (loss := loss-r) (by linarith)
  have b := sample_floor w mass hd.le (loss := loss) (by linarith)
  obtain ⟨hx,hz⟩ := equality hn ((div_le_iff₀ hm).mpr (by
    nlinarith [mul_le_mul_of_nonneg_right budget (show 0 ≤ 1+loss by linarith)])) best
  have he := (div_eq_one_iff_eq hm.ne').mp hx
  subst loss
  have hh : (H : ℝ) = M := by linarith
  refine ⟨he, hh, rfl, ?_⟩
  rw [hh] at a
  by_contra hne
  have hp := mul_pos hm (lt_of_le_of_ne hr (Ne.symm hne))
  nlinarith

theorem winner {m H : ℕ} (hm : 2 ≤ m) (w : Fin H → ℝ) (mass : ∑ i, w i = 1)
    {D loss : ℝ} (hd : 0 < D) (budget : (H : ℝ) ≤ (m:ℝ)^3)
    (hn : 0 ≤ loss) (best : 1 ≤ score (D/(m:ℝ)^3) loss)
    (z : Fin 3 → ℂ) (r : ℕ → ℝ)
    (row : ∀ t : ℕ, 0 < t → t < m^3 →
      0 ≤ r t ∧ D * ∑ i, (w i)^2 + r t ≤ 1+loss ∧
      (D = (m:ℝ)^3 → (H:ℝ) = (m:ℝ)^3 → r t = 0 → (∏ i, harmonic (z i) m t) = 0)) :
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (z i ^ m = 1 ∧ z i ≠ 1) ∧
      (z j ^ (m^2) = 1 ∧ z j ^ m ≠ 1) ∧
      (z k ^ (m^3) = 1 ∧ z k ^ (m^2) ≠ 1) := by
  apply hierarchy hm
  intro t ht hu
  obtain ⟨hp,hb,hz⟩ := row t ht hu
  obtain ⟨hD,hH,_,hzero⟩ := forced w mass (by positivity) hd budget hn hp hb best
  exact hz hD hH hzero

/-- Single-channel silence can cheat once unit gain is removed. -/
theorem silence : score 1 (-1) > score 1 0 := by norm_num [score]

/-- In the weaker inverse-power contest, a rectangular tight frame
can tie despite a larger digit width. -/
theorem neutral {x : ℝ} (hx : 0 < x) : x / (1+(x-1)) = 1 := by
  rw [show (1:ℝ)+(x-1) = x by ring, div_self hx.ne']

/-- A point mutation cannot escape this nonoptimal productive state.
Values are power numerators on the 27-reading grid. -/
def labels (a b c : ℕ) :=
  (List.range 3).flatMap fun i => (List.range 3).flatMap fun j =>
    (List.range 3).map fun k => (a*i+b*j+c*k)%27

def numerator (a b c : ℕ) :=
  let s := labels a b c
  (s.map fun x => s.count x).sum

set_option maxHeartbeats 6000000 in
theorem trap :
    numerator 1 4 7 = 35 ∧ numerator 1 3 9 = 27 ∧
      (List.range 10).all (fun x => 35 ≤ numerator x 4 7 &&
        35 ≤ numerator 1 x 7 && 35 ≤ numerator 1 4 x) = true := by
  decide +kernel

/-- Retain the higher-scoring resident. Any state-independent lower
bound on the chance of a successful challenge gives this failure bound. -/
theorem race (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) (miss : ℕ → ℝ)
    (start : miss 0 ≤ 1) (step : ∀ i, miss (i+1) ≤ (1-p)*miss i) (n : ℕ) :
    miss n ≤ (1-p)^n ∧ (1+(n:ℝ)*p)*miss n ≤ 1 := by
  have hs : miss n ≤ (1-p)^n := by
    induction n with
    | zero => simpa using start
    | succ n ih =>
      rw [pow_succ']
      exact (step n).trans (mul_le_mul_of_nonneg_left ih (by linarith))
  refine ⟨hs, ?_⟩
  calc
    _ ≤ (1+(n:ℝ)*p)*(1-p)^n := mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ (1+p)^n*(1-p)^n := mul_le_mul_of_nonneg_right
      (one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ p) n) (by
        exact pow_nonneg (by linarith) _)
    _ ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)

end
end ShearRace
