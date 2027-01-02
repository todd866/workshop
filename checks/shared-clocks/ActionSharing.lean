import ActionBudget

namespace ActionSharing

-- Counts may be relaxed to real numbers. x is the reset price divided by pair energy.
noncomputable def credit (n k x : ℝ) : ℝ :=
  k * max 0 (1-x/2) + (n-k) * max 0 (1-x)

theorem separate (b n k x : ℝ) (hb : 0 ≤ b) (hk : k ≤ n)
    (hx : 0 ≤ x) (budget : n ≤ b*x) :
    credit n k x ≤ b/2 := by
  unfold credit
  calc
    _ ≤ n * max 0 (1-x/2) := by
      nlinarith [mul_le_mul_of_nonneg_left (max_le_max (le_refl (0:ℝ))
        (show 1-x ≤ 1-x/2 by linarith)) (sub_nonneg.mpr hk)]
    _ ≤ b*x * max 0 (1-x/2) := by gcongr
    _ ≤ b/2 := by
      rcases le_total (1-x/2) 0 with h'|h'
      · rw [max_eq_left h']; nlinarith
      · rw [max_eq_right h']
        nlinarith [mul_nonneg hb (sq_nonneg (x-1))]

theorem octave (b n m k x : ℝ) (hb : 0 ≤ b)
    (km : k ≤ m) (hx : 0 ≤ x)
    (slow : n ≤ b*x) (fast : m ≤ b*x/2) :
    min (credit n k x) (credit m k (x/2)) ≤ 8*b/25 := by
  unfold credit
  by_cases h : x ≤ 4/5
  · apply min_le_of_right_le
    rw [max_eq_right (by linarith : 0 ≤ 1-x/2/2), max_eq_right (by linarith : 0 ≤ 1-x/2)]
    have h₁ := mul_nonneg (sub_nonneg.mpr km) hx
    have h₂ := mul_le_mul_of_nonneg_right fast (show 0 ≤ 1-x/4 by linarith)
    have h₃ := mul_nonneg hb (mul_nonneg (show 0 ≤ 4/5-x by linarith)
      (show 0 ≤ 16/5-x by linarith))
    nlinarith
  apply min_le_of_left_le
  by_cases h' : x ≤ 1
  · rw [max_eq_right (by linarith : 0 ≤ 1-x/2), max_eq_right (by linarith : 0 ≤ 1-x)]
    have h₁ := mul_le_mul_of_nonneg_right slow (sub_nonneg.mpr h')
    have h₂ := mul_le_mul_of_nonneg_right (km.trans fast) hx
    have h₃ := mul_nonneg hb (mul_nonneg (show 0 ≤ x-4/5 by linarith)
      (show 0 ≤ x-8/15 by linarith))
    nlinarith
  rw [max_eq_left (by linarith : 1-x ≤ 0)]
  rcases le_total (1-x/2) 0 with h''|h''
  · rw [max_eq_left h'']; nlinarith
  · rw [max_eq_right h'']
    nlinarith [mul_le_mul_of_nonneg_right (km.trans fast) h'',
      mul_nonneg hb (sq_nonneg (x-1))]

theorem sharp :
    min (credit 8 4 (4/5)) (credit 4 4 (2/5)) = 16/5 ∧
    credit 10 10 1 = 5 ∧
    ActionBudget.score 5 2 1 1 = 5/2 := by norm_num [credit, ActionBudget.score]

theorem redshift (L E N : ℝ) (hn : 0 < N) :
    (L/N)/(E/N) = L/E := by
  rw [div_div_div_cancel_right₀ hn.ne']

def unpair (p : Bool × Bool) : Bool × Bool := (p.1, xor p.1 p.2)

theorem reversible (p : Bool × Bool) : unpair (unpair p) = p := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem compress (a : Bool) : unpair (a,a) = (a,false) := by cases a <;> rfl

-- Overlap magnitude of two normalized pure states. An exact unitary copier
-- with the same final ancillary state would require c = c^2.
theorem copyObstruction (c : ℝ) (h : 0 < c) (h' : c < 1) : c ≠ c^2 := by
  nlinarith

-- In the computational basis, reversing a CNOT on (a,b,0,0) in
-- the ordering 00,10,01,11 yields amplitudes a at 00 and b at 11.
def productState (ψ : Bool × Bool → ℂ) : Prop :=
  ∃ u v : Bool → ℂ, ∀ i j, ψ (i,j) = u i * v j

theorem correlated (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ productState (fun p => if p.1 = p.2 then (if p.1 then b else a) else 0) := by
  rintro ⟨u,v,h⟩
  have h₁ := h false false
  have h₂ := h true true
  have h₃ := h false true
  simp at h₁ h₂ h₃
  exact (mul_ne_zero (left_ne_zero_of_mul (h₁ ▸ ha : u false * v false ≠ 0))
    (right_ne_zero_of_mul (h₂ ▸ hb : u true * v true ≠ 0))) (mul_eq_zero.mpr h₃)

theorem coherentReset (a b : ℂ) (i j : Bool) :
    (let p := unpair (i,j)
     if p.1 = p.2 then (if p.1 then b else a) else 0) =
      (if i then b else a) * (if j then 0 else 1) := by
  cases i <;> cases j <;> simp [unpair]

theorem sharedWins (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    x/(x+y) < x*(16/5)/(x*(16/5)+y*(5/2)) ∧
    x*(16/5)/(x*(16/5)+y*5) < x/(x+y) := by
  constructor <;> rw [div_lt_div_iff₀ (by positivity) (by positivity)] <;>
    nlinarith [mul_pos hx hy]
end ActionSharing
