import Mathlib

/- The two independent reservoirs pay in full before the next unstrained
   crossing. Analytic error estimates and the time comparison are in the note. -/
namespace RayWrite
noncomputable section

theorem crossing (x a b e : ℝ) (ha : |a| ≤ e) (hb : |b| ≤ e)
    (h : x + a = -x + b) : |x| ≤ e := by
  rw [abs_le] at *
  constructor <;> linarith

theorem moving (x v : ℝ) (hx : |x| ≤ 1/1000000)
    (he : 1/4000000 ≤ (v^2 + (241/45)*x^2)/2) :
    1/2000 < |v| := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hs
  by_contra! h
  have hv := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hv
  linarith

theorem signs (v a b : ℝ) (hv : 1/2000 < |v|)
    (ha : |a| ≤ 1/10000) (hb : |b| ≤ 1/10000) :
    (0 < v+a ∧ -v+b < 0) ∨ (v+a < 0 ∧ 0 < -v+b) := by
  rw [abs_le] at ha hb
  rcases lt_abs.mp hv with h | h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

theorem write (x v a b c d : ℝ) (ha : |a| ≤ 1/1000000) (hb : |b| ≤ 1/1000000)
    (hc : |c| ≤ 1/10000) (hd : |d| ≤ 1/10000)
    (h : x+a = -x+b) (he : 1/4000000 ≤ (v^2 + (241/45)*x^2)/2) :
    (v+c)*(-v+d) < 0 := by
  rcases signs v c d (moving x v (crossing x a b _ ha hb h) he) hc hd with h1 | h1
  · exact mul_neg_of_pos_of_neg h1.1 h1.2
  · exact mul_neg_of_neg_of_pos h1.1 h1.2

theorem invertOne (v w : ℝ) (h : v*w < 0) : 0 < v*(-w) := by
  rw [mul_neg]
  exact neg_pos.mpr h

theorem payBoth (a b w e c : ℝ) (ha : |a-w| ≤ e) (hb : |b-w| ≤ e)
    (h : c ≤ w-e) : c ≤ a ∧ c ≤ b := by
  rw [abs_le] at ha hb
  constructor <;> linarith

theorem cannotPay (a w e c : ℝ) (ha : |a-w| ≤ e) (h : w+e < c) :
    a < c := by
  rw [abs_le] at ha
  linarith

theorem balance (a b c : ℝ) (ha : c/2 ≤ a) (hb : c/2 ≤ b) :
    0 ≤ a-c/2 ∧ 0 ≤ b-c/2 ∧ a-c/2+(b-c/2)+c = a+b := by
  exact ⟨sub_nonneg.mpr ha, sub_nonneg.mpr hb, by ring⟩

theorem firstChild (w : ℝ) (lo : 0.00365 ≤ w) (hi : w ≤ 0.0038) :
    0.006/2 < w*(1-0.0001)-0.00001 ∧
    w+0.00001 < 2*0.006/2 ∧ w+0.00001 < 0.03/2 := by
  constructor
  · linarith
  constructor <;> linarith

theorem manyChildren (w : ℝ) (lo : 0.3693 ≤ w) (hi : w ≤ 0.3702) :
    123*0.006/2 < w*(1-0.0001)-0.00001 ∧ w+0.00001 < 124*0.006/2 ∧
    24*0.03/2 < w*(1-0.0001)-0.00001 ∧ w+0.00001 < 25*0.03/2 ∧
    3*0.2/2 < w*(1-0.0001)-0.00001 ∧ w+0.00001 < 4*0.2/2 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem window (w c r e : ℝ) (hw : 0 < w)
    (h : |w*(1-r)-c| ≤ e) :
    1-(c+e)/w ≤ r ∧ r ≤ 1-(c-e)/w := by
  rw [abs_le] at h
  constructor
  · rw [sub_le_comm, le_div_iff₀ hw]
    linarith
  · rw [le_sub_comm, div_le_iff₀ hw]
    linarith

/-- An occupied vertex may have any local phases. Its distinct children
    are indexed by physical birth events. -/
theorem transmitted {α : Type*} (child : α → ℕ → α) (good : α → Prop)
    (allBirths : ∀ x j, good (child x j)) (root : α)
    (path : ℕ → ℕ) (line : ℕ → α) (init : line 0 = root)
    (next : ∀ n, line (n+1) = child (line n) (path n)) :
    line 0 = root ∧ ∀ n, good (line (n+1)) := by
  refine ⟨init, ?_⟩
  intro n
  rw [next]
  exact allBirths _ _

theorem localToDepth {α β : Type*} (s : Finset α) (t : Finset β)
    (w : α → ℝ) (d : α → β → ℝ) (c : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hd : ∀ i ∈ s, (∑ j ∈ t, d i j) ≤ c) :
    (∑ i ∈ s, ∑ j ∈ t, w i * d i j) ≤ (∑ i ∈ s, w i)*c := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hd i hi) (hw i hi)

theorem depthUpper (m : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (h0 : m 0 = 1)
    (step : ∀ n, m (n+1) ≤ m n*c) (n : ℕ) : m n ≤ c^n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [pow_succ]
    exact (step n).trans (mul_le_mul_of_nonneg_right ih hc)

theorem totalUpper (m : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (hlt : c < 1)
    (h0 : m 0 = 1) (step : ∀ n, m (n+1) ≤ m n*c) (n : ℕ) :
    (∑ j ∈ Finset.range n, m j) ≤ 1/(1-c) := by
  have h1 := Finset.sum_le_sum (s := Finset.range n)
    (fun j _ => depthUpper m c hc h0 step j)
  apply h1.trans
  rw [le_div_iff₀ (by linarith : 0 < 1-c)]
  have h := geom_sum_mul c n
  linarith [pow_nonneg hc n]

theorem lowerCut (a : ℕ → ℝ) (ha : 1 ≤ a 0)
    (step : ∀ n, a n ≤ a (n+1)) (n : ℕ) : 1 ≤ a n := by
  induction n with
  | zero => exact ha
  | succ n ih => exact ih.trans (step n)

theorem lowerCount {α : Type*} (s : Finset α) (w : α → ℝ) (c : ℝ)
    (hc : 0 < c) (h : ∀ i ∈ s, w i ≤ c) (ht : 1 ≤ ∑ i ∈ s, w i) :
    1/c ≤ (s.card : ℝ) := by
  rw [div_le_iff₀ hc]
  simpa using ht.trans (Finset.sum_le_sum h)

end
end RayWrite
