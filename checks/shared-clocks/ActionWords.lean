import ActionTicks

namespace ActionWords
open Finset
abbrev Word (n : ℕ) := Fin n → Bool
variable {n : ℕ}

def hit (x y : Bool) : ℕ := if x && y then 1 else 0
def localCount (x y : Word n) := ∑ i, hit (x i) (y i)
def collective (x y : Word n) := localCount x y % 2
def signAt (a b : Bool) : ℝ := (-1:ℝ)^hit a b
def phase (x y : Word n) : ℝ := (-1:ℝ)^localCount x y

theorem same (x y : Word n) : (-1:ℝ)^collective x y = phase x y := by
  unfold collective phase
  conv_rhs => rw [← Nat.mod_add_div (localCount x y) 2, pow_add, pow_mul]
  norm_num

theorem product (x y : Word n) :
    phase x y = ∏ i, signAt (x i) (y i) := by
  unfold phase localCount signAt
  rw [prod_pow_eq_pow_sum]

theorem distinguish (x z : Word n) (h : x ≠ z) :
    ∑ y, phase x y * phase z y = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ z i := by
    by_contra! he
    exact h (funext he)
  simp_rw [product, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ => Bool)
    (fun j b => signAt (x j) b * signAt (z j) b)]
  apply prod_eq_zero (mem_univ i)
  rw [Fintype.sum_bool]
  cases hx : x i <;> cases hz : z i <;> simp [hx,hz,signAt,hit] at hi ⊢

theorem diagonal (x : Word n) : ∑ y, phase x y * phase x y = (2:ℝ)^n := by
  have h (y : Word n) : phase x y * phase x y = 1 := by
    unfold phase
    rw [← mul_pow]
    norm_num
  simp [h, Word]

theorem blank (y : Word n) : phase (fun _ => false) y = 1 := by
  simp [phase, localCount, hit]

theorem flatCost (x : Word n) (hx : x ≠ fun _ => false) :
    2*(∑ y, (collective x y:ℝ)) = (2:ℝ)^n := by
  have h := distinguish x (fun _ => false) hx
  simp only [blank, mul_one] at h
  have e (y : Word n) : 2*(collective x y:ℝ) = 1-phase x y := by
    rw [← same]
    have hb : collective x y < 2 := Nat.mod_lt _ (by decide)
    interval_cases k : collective x y <;> norm_num
  rw [mul_sum]
  simp_rw [e, sum_sub_distrib, h]
  simp [Word]

-- Every additive encoding by integer half-turns costs at least n/2
-- on the all-active input, if each singleton is orthogonal to blank.
variable {α : Type} [Fintype α]
theorem additive (p : α → ℝ) (hp : ∀ y, 0 ≤ p y) (hs : ∑ y, p y = 1)
    (k : Fin n → α → ℕ) (h : ∀ i, ∑ y, p y * (-1:ℝ)^k i y = 0) :
    (n:ℝ) ≤ 2*(∑ y, p y * ∑ i, (k i y:ℝ)) := by
  have bound (i : Fin n) : 1 ≤ 2*(∑ y, p y * (k i y:ℝ)) := by
    have v : ∑ y, p y * (1-(-1:ℝ)^k i y) = 1 := by
      simp_rw [mul_sub, mul_one, sum_sub_distrib, h i, hs, sub_zero]
    rw [← v, mul_sum]
    apply sum_le_sum
    intro y _
    have a : 1-(-1:ℝ)^k i y ≤ 2*(k i y:ℝ) := by
      by_cases he : k i y = 0
      · simp [he]
      have hl : (1:ℝ) ≤ k i y := by exact_mod_cast Nat.pos_of_ne_zero he
      have hab : |(-1:ℝ)^k i y| = 1 := by simp
      linarith [neg_le_abs ((-1:ℝ)^k i y)]
    nlinarith [mul_le_mul_of_nonneg_left a (hp y)]
  simp_rw [mul_sum]
  rw [sum_comm]
  simpa [mul_sum] using sum_le_sum (s := univ) (fun i _ => bound i)

def toggle (i : Fin n) : Equiv.Perm (Word n) where
  toFun y j := if j = i then !(y j) else y j
  invFun y j := if j = i then !(y j) else y j
  left_inv y := by funext j; by_cases h : j = i <;> simp [h]
  right_inv y := by funext j; by_cases h : j = i <;> simp [h]

theorem opposite (i : Fin n) (y : Word n) :
    phase (fun _ => true) (toggle i y) = -phase (fun _ => true) y := by
  rw [product, product, ← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ (fun j => signAt true (y j)) (mem_univ i)]
  have e : (∏ j ∈ univ.erase i, signAt true (toggle i y j)) =
      ∏ j ∈ univ.erase i, signAt true (y j) := by
    apply prod_congr rfl
    intro j hj
    simp [toggle, (mem_erase.mp hj).1]
  rw [e]
  cases h : y i <;> simp [toggle,signAt,hit,h]

-- A positive diagonal term may depend on at most d coordinates.
theorem locality (d : ℕ) (S : α → Finset (Fin n)) (hd : ∀ a, (S a).card ≤ d)
    (u : α → Word n → ℝ) (hu : ∀ a y, 0 ≤ u a y)
    (outside : ∀ a i y, i ∉ S a → u a (toggle i y) = u a y)
    (k : Word n → ℕ) (spec : ∀ y, ∑ a, u a y = (k y:ℝ))
    (target : ∀ y, (-1:ℝ)^k y = phase (fun _ => true) y) :
    (n:ℝ)*2^n ≤ 2*d*(∑ y, (k y:ℝ)) := by
  let v (i : Fin n) (y : Word n) := ∑ a, if i ∈ S a then u a y else 0
  have edge (i : Fin n) (y : Word n) : 1 ≤ v i y + v i (toggle i y) := by
    have ne : k (toggle i y) ≠ k y := by
      intro eq
      have e := target (toggle i y)
      rw [eq, target, opposite] at e
      unfold phase at e
      have nz := pow_ne_zero (localCount (fun _ => true) y) (by norm_num : (-1:ℝ) ≠ 0)
      exact nz (by linarith)
    have gap : 1 ≤ |(k (toggle i y):ℝ) - k y| := by
      rcases lt_or_gt_of_ne ne with h|h
      · have t : (k (toggle i y):ℝ)+1 ≤ k y := by exact_mod_cast h
        linarith [neg_le_abs ((k (toggle i y):ℝ) - k y)]
      · have t : (k y:ℝ)+1 ≤ k (toggle i y) := by exact_mod_cast h
        linarith [le_abs_self ((k (toggle i y):ℝ) - k y)]
    apply gap.trans
    rw [← spec, ← spec, ← sum_sub_distrib]
    unfold v
    rw [← sum_add_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro a _
    by_cases h : i ∈ S a
    · simp only [h, ite_true]
      exact abs_le.mpr ⟨by linarith [hu a (toggle i y)], by linarith [hu a y]⟩
    · simp [h, outside a i y h]
  have each (i : Fin n) : (2:ℝ)^n ≤ 2*∑ y, v i y := by
    have e := sum_le_sum (s := univ) (fun y _ => edge i y)
    rw [sum_add_distrib, Equiv.sum_comp (toggle i) (v i)] at e
    simpa [Word, two_mul] using e
  have count (y : Word n) : ∑ i, v i y ≤ d*(k y:ℝ) := by
    unfold v
    rw [sum_comm, ← spec, mul_sum]
    apply sum_le_sum
    intro a _
    rw [← sum_filter]
    simpa using mul_le_mul_of_nonneg_right
      (show ((S a).card:ℝ) ≤ d by exact_mod_cast hd a) (hu a y)
  have t := sum_le_sum (s := univ) (fun i _ => each i)
  rw [← mul_sum, sum_comm] at t
  have e := sum_le_sum (s := univ) (fun y _ => count y)
  rw [← mul_sum] at e
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at t
  linarith

theorem shellBits {R N M U : ℝ} (s : ActionShell.Shell R N M U)
    (f w h : ℝ) (hh : 0 < h) (hw : 0 < w)
    (photon : R = 3*M) (fast : w*R = N) (d : ℕ) (k : Word n → ℕ)
    (bound : (n:ℝ)*2^n ≤ 2*d*(∑ y, (k y:ℝ)))
    (budget : Real.pi*h*w*(∑ y, (k y:ℝ))/2^n ≤ f*M) :
    Real.pi*h*n ≤ 2*d*f*N*R^2 := by
  have e : Real.pi*h*n*w ≤ 2*d*f*M := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^n)
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^n)] at budget
    linarith only [mul_le_mul_of_nonneg_left bound
      (by positivity : 0 ≤ Real.pi*h*w),
      mul_le_mul_of_nonneg_left budget (by positivity : (0:ℝ) ≤ 2*d)]
  simpa using ActionTicks.areaCap (K := n+1) s (2*d*f) w h photon fast
    (by simpa using e)
end ActionWords
