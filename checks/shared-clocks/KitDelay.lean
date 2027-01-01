import Mathlib

/-! Algebra and finite comparisons for KIT_DELAY.md. The physical trajectory,
the readout reduction and the full lag scan are external to this file. -/
namespace KitDelay

def turns (b : ℕ) := b / Nat.gcd b 138
def laps (a b c : ℕ) := Nat.lcm (Nat.lcm (turns a) (turns b)) (turns c)

def test (a b c : ℕ) : Bool :=
  if 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a+b+c ≤ 23 then
    decide (0 < laps a b c ∧ (laps a b c ≤ 154 ∨ (a = 5 ∧ b = 7 ∧ c = 11)))
  else true

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
theorem allocation_table :
    ((List.range 8).all fun a => (List.range 12).all fun b =>
      (List.range 22).all fun c => test a b c) = true := by decide +kernel

theorem allocation {a b c : ℕ} (h : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (budget : a+b+c ≤ 23) :
    0 < laps a b c ∧ (laps a b c ≤ 154 ∨ (a = 5 ∧ b = 7 ∧ c = 11)) := by
  have z := allocation_table
  simp only [List.all_eq_true, List.mem_range] at z
  simpa [test,h,hab,hbc,budget] using z a (by omega) b (by omega) c (by omega)

theorem witnesses : laps 5 7 11 = 385 ∧ laps 4 7 11 = 154 ∧
    (77*138)%5 = 1 ∧ (154*138)%5 = 2 ∧ (77*138)%7 = 0 ∧ (77*138)%11 = 0 := by
  decide +kernel

theorem reset {b n : ℕ} (h : turns b ∣ n) : b ∣ n * 138 := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨t,ht⟩ := Nat.gcd_dvd_right b 138
  refine ⟨k*t, ?_⟩
  calc
    n*138 = n*(Nat.gcd b 138 * t) := congrArg (n*·) ht
    _ = (turns b * Nat.gcd b 138) * (k*t) := by rw [hk]; ring
    _ = b * (k*t) := by rw [turns, Nat.div_mul_cancel (Nat.gcd_dvd_left b 138)]

theorem joint_reset (a b c : ℕ) :
    a ∣ laps a b c * 138 ∧ b ∣ laps a b c * 138 ∧ c ∣ laps a b c * 138 := by
  exact ⟨reset (dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _)),
    reset (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_left _ _)),
    reset (Nat.dvd_lcm_right _ _)⟩

def mismatch (w : Fin 5 → Bool) (k : Fin 5) : ℕ :=
  ∑ i : Fin 5, if w i = w (i+k) then 0 else 1

theorem five_bound (w : Fin 5 → Bool) :
    mismatch w 1 ≤ 2 ∨ mismatch w 2 ≤ 2 := by
  let f (a b c d e : Bool) : Fin 5 → Bool := ![a,b,c,d,e]
  have all : ∀ a b c d e : Bool, mismatch (f a b c d e) 1 ≤ 2 ∨
      mismatch (f a b c d e) 2 ≤ 2 := by
    unfold f
    decide +kernel
  have rep : f (w 0) (w 1) (w 2) (w 3) (w 4) = w := by
    funext i
    fin_cases i <;> rfl
  simpa only [rep] using all (w 0) (w 1) (w 2) (w 3) (w 4)

theorem capped (x : ℕ) (h : x ≤ 2) :
    (452:ℚ)/492 * (x/5:ℚ) ≤ 226/615 := by
  have : (x:ℚ) ≤ 2 := by exact_mod_cast h
  linarith

theorem energy_split (x y : ℝ) :
    ((x+y)/2)^2 + ((x-y)/2)^2 = (x^2+y^2)/2 := by ring

theorem delay_power {I : Type} [Fintype I] (x y : I → ℝ)
    (same : ∑ i, y i ^ 2 = ∑ i, x i ^ 2) :
    ∑ i, ((x i - y i)/2)^2 = ((∑ i, x i^2) - ∑ i, x i*y i)/2 := by
  simp_rw [show ∀ i, ((x i-y i)/2)^2 =
    x i^2/4 + y i^2/4 - (x i*y i)/2 from fun i => by ring]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.sum_div, ← Finset.sum_div, same]
  ring

theorem robust {C : ℝ} (h : C ≤ 50204) :
    226/615 ≤ (189420-C)/(2*189420) := by linarith

theorem fractional_delay {f a b c : ℝ} (lf : 0 ≤ f) (uf : f ≤ 1)
    (ha : c ≤ a) (hb : c ≤ b) : c ≤ (1-f)*a + f*b := by
  nlinarith [mul_nonneg (sub_nonneg.mpr uf) (sub_nonneg.mpr ha),
    mul_nonneg lf (sub_nonneg.mpr hb)]

end KitDelay
