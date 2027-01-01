import Mathlib

/-! Local mechanics and selection algebra for KIT_SEAL.md. The enumeration
of communicating classes, asymptotics and population interpretation are written. -/
namespace KitSeal

section Mechanics
variable {V : Type} [DecidableEq V]

/-- p maps an inlet to its predecessor. Swapping equal-height outgoing
ends changes no incoming height, hence changes no carrier balance. -/
theorem swap_balance (p : Equiv.Perm V) (x q : V → ℕ) {a b : V}
    (h : x a = x b) (i : V) :
    q i + x (Equiv.swap a b (p i)) - x i = q i + x (p i) - x i := by
  by_cases ha : p i = a
  · simp [ha, h]
  by_cases hb : p i = b
  · simp [hb, h]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

omit [DecidableEq V] in
theorem frozen (p : Equiv.Perm V) (x : V → ℕ)
    (cyc : ∀ i j, ∃ m : ℕ, (p^[m]) i = j)
    (legal : ∀ i, x i ≤ x (p i)) (a b : V) : x a = x b := by
  have le (i j : V) : x i ≤ x j := by
    obtain ⟨m,rfl⟩ := cyc i j
    induction m with
    | zero => exact le_rfl
    | succ m ih => rw [Function.iterate_succ_apply']; exact ih.trans (legal _)
  exact le_antisymm (le a b) (le b a)

omit [DecidableEq V] in
theorem no_motion (p : Equiv.Perm V) (x : V → ℕ)
    (cyc : ∀ i j, ∃ m : ℕ, (p^[m]) i = j)
    (legal : ∀ i, x i ≤ x (p i)) (i : V) : x (p i) - x i = 0 := by
  rw [frozen p x cyc legal (p i) i, Nat.sub_self]

omit [DecidableEq V] in
/-- Simple-arc lead bound with explicit carrier mass. -/
theorem lead (p : Equiv.Perm V) (x q : V → ℕ)
    (legal : ∀ i, x i ≤ x (p i) + q i) (i : V) (m : ℕ) :
    x i ≤ x ((p^[m]) i) + ∑ j ∈ Finset.range m, q ((p^[j]) i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Finset.sum_range_succ]
    have := legal ((p^[m]) i)
    omega
end Mechanics

/-- Deficits on a run without new carriers are nondecreasing. -/
theorem deficit {x y K : ℕ} (h : y ≤ x) : K-x ≤ K-y := by omega

/-- If a seed follows a deficit of at least two, every entry in
its segment has positive deficit. -/
theorem costly_run (d : ℕ → ℕ) (hd : 2 ≤ d 0) (hs : d 0 ≤ d 1 + 1)
    (hm : ∀ i, d (i+1) ≤ d (i+2)) (a : ℕ) :
    a ≤ ∑ i ∈ Finset.range a, d (i+1) := by
  have pos (i : ℕ) : 1 ≤ d (i+1) := by
    induction i with
    | zero => change 1 ≤ d 1; omega
    | succ i ih => exact ih.trans (hm i)
  simpa using Finset.sum_le_sum (s := Finset.range a) (fun i _ => pos i)

noncomputable section
/-- The one-loop and two-loop contractions agree on rank-one factors
with a common left vector. Apply to the limiting segment weights. -/
theorem two_routes {V : Type} [Fintype V] (a b c : V → ℝ) :
    (∑ i, a i*b i)*(∑ j, a j*c j) =
      ∑ i, ∑ j, (a i*b j)*(a j*c i) := by
  rw [Finset.sum_mul, Finset.sum_comm]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A full permutation on h sites has h! orderings. Requiring every cycle
to meet one of i willing sites leaves i*(h-1)! possibilities by insertion.
The k mandatory sites are already on cycles when the others are inserted. -/
theorem insert_count (k b : ℕ) :
    (k+1).factorial * ∏ j ∈ Finset.range b, (k+1+j) =
    (k+1) * (k+b).factorial := by
  induction b with
  | zero => simp [Nat.factorial_succ]
  | succ b ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, ← Nat.add_assoc k b 1,
      Nat.factorial_succ, show k+1+b = k+b+1 by omega]
    ring

/-- Normalizer and first moment of the triangular weights from two runs. -/
theorem triangular (n : ℕ) :
    2*(∑ i ∈ Finset.range (n+1), ((n:ℝ)+1-i)) = ((n:ℝ)+1)*(n+2) ∧
    6*(∑ i ∈ Finset.range (n+1), (i:ℝ)*(n+1-i)) = (n:ℝ)*(n+1)*(n+2) := by
  have idx (m : ℕ) : 2*(∑ i ∈ Finset.range m, (i:ℝ)) = (m:ℝ)*(m-1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      push_cast
      linarith
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun i => (i:ℝ)*(_+1-i))]
    push_cast
    have a := ih.1
    have b := ih.2
    have c := idx (n+1)
    push_cast at c
    simp only [show ∀ i : ℕ, (n:ℝ)+1+1-i = (n+1-i)+1 by intro i; ring,
      mul_add, mul_one, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at *
    push_cast at *
    constructor <;> linarith

theorem mean_fraction {n z m : ℝ} (hz : 2*z = (n+1)*(n+2))
    (hm : 6*m = n*(n+1)*(n+2)) (hn : 0 < n) :
    m/(n*z) = 1/3 := by
  have : 0 < z := by nlinarith
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  linarith [congrArg (fun x => n*x) hz]

/-- If the two visible laws can be coupled with rare mismatches, every
Boolean classifier has a small difference in acceptance probabilities. -/
theorem coupling {I X : Type} [Fintype I] [DecidableEq X] (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (a b : I → X) (test : X → Bool) :
    |(∑ i, if test (a i) then w i else 0) - (∑ i, if test (b i) then w i else 0)| ≤
      ∑ i, if a i = b i then 0 else w i := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  by_cases h : a i = b i
  · simp [h]
  · simp only [h, ↓reduceIte]
    split_ifs <;> simp [abs_of_nonneg (hw i), hw i]

/-- Local survival pays one when a carrier can return after contacts freeze.
The restrictive rule pays c in either environment. -/
def edge (r c : ℝ) := r*(1-c-2/3) + (1-r)*((2/3-c)-2/3)

theorem edge_sign (r c : ℝ) : 0 < edge r c ↔ 3*c < r := by
  unfold edge
  constructor <;> intro h <;> linarith

theorem finite_margin {r c a b ε : ℝ} (h : |a-(1/3-c)| ≤ ε)
    (g : |b-(-c)| ≤ ε) (hr : 0 ≤ r) (hu : r ≤ 1) :
    |r*a+(1-r)*b - edge r c| ≤ ε := by
  rw [abs_le] at *
  unfold edge
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h.1 hr,
    mul_le_mul_of_nonneg_left h.2 hr,
    mul_le_mul_of_nonneg_left g.1 (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left g.2 (sub_nonneg.mpr hu)]

theorem takeover {p a b : ℝ} (hp : 0 < p) (hp' : p < 1)
    (ha : 0 < a) (hb : 0 < b) :
    (1-p) < (1-p)*a / ((1-p)*a + p*b) ↔ b < a := by
  have h : 0 < 1-p := by linarith
  rw [lt_div_iff₀ (by positivity)]
  have h' := mul_pos hp h
  conv_rhs => rw [← mul_lt_mul_iff_right₀ h']
  constructor <;> intro ht <;> linarith
end
end KitSeal
