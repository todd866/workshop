import Mathlib

/-! Deterministic carrier contours. See KIT_CONTOUR.md for the tree,
counting and sampling assumptions. -/
namespace KitContour

/-- Routing to the next port, updating the phase only across the cut.
Port zero is the return to the predecessor. Branch order may depend on
the phase. -/
def scatter {P D : Type} (turn : Equiv.Perm P) (route : P → Equiv.Perm D)
    (parent : D) [DecidableEq D] (s : P × D) : P × D :=
  let out := route s.1 s.2
  (if out = parent then turn s.1 else s.1, out)

def rewind {P D : Type} (turn : Equiv.Perm P) (route : P → Equiv.Perm D)
    (parent : D) [DecidableEq D] (s : P × D) : P × D :=
  let old := if s.2 = parent then turn.symm s.1 else s.1
  (old, (route old).symm s.2)

theorem local_equivalence {P D : Type} (turn : Equiv.Perm P)
    (route : P → Equiv.Perm D) (parent : D) [DecidableEq D] :
    Function.LeftInverse (rewind turn route parent) (scatter turn route parent) ∧
    Function.RightInverse (rewind turn route parent) (scatter turn route parent) := by
  constructor
  · rintro ⟨p,d⟩
    by_cases h : route p d = parent
    · subst parent; simp [rewind, scatter]
    · simp [rewind, scatter,h]
  · rintro ⟨p,d⟩
    by_cases h : d = parent
    · subst d; simp [rewind, scatter]
    · simp [rewind, scatter,h]

/-- A depth on a closed loop with two spaces per site.
The carrier sees its own store full exactly at loop completion. -/
theorem local_pulse (m j : ℕ) (hm : 0 < m) (hj : j ≤ 2*m) :
    j / m = 2 ↔ j = 2*m := by
  constructor
  · intro h
    exact Nat.le_antisymm hj ((Nat.le_div_iff_mul_le hm).mp h.ge)
  · intro h
    rw [h, Nat.mul_div_cancel _ hm]

/-- Each subtree is entered and left once. Witnesses are rearrangements
of the expected directed edges. No independence of child orders is used. -/
theorem excursion {E : Type} (down up : E) (blocks : List (List E))
    (actual : List (List E)) (ord : actual.Perm blocks) :
    (down :: (actual.flatten ++ [up])).Perm (down :: up :: blocks.flatten) := by
  apply List.Perm.cons
  exact (List.perm_append_comm.trans (List.Perm.cons up ord.flatten))

/-- Independent phase increments commute. -/
theorem rotor_order {I A : Type} [AddCommMonoid A] (f : I → A)
    {a b : List I} (h : a.Perm b) : (a.map f).sum = (b.map f).sum :=
  (h.map f).sum_eq

/-- At any common return, a private rotor that makes a coprime number
of steps can produce every residue. -/
theorem rotor_cancel {period turns : ℕ} (co : Nat.Coprime period turns)
    (x y : ℕ) : x*turns ≡ y*turns [MOD period] ↔ x ≡ y [MOD period] := by
  constructor
  · intro h
    exact Nat.ModEq.cancel_right_of_coprime co h
  · exact fun h => h.mul_right turns

noncomputable section

def pulseRate (n leaves edges : ℝ) := n * leaves / (2*edges)

/-- The gain from making one site binary. The leaf count at that
site quadruples. The denominator changes as well. -/
theorem change (n l a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    pulseRate n (4*l) b - pulseRate n l a =
      pulseRate n (4*l) b * ((4*a-b)/(4*a)) := by
  unfold pulseRate
  field_simp

/-- Conditional on the combinatorial bounds in the note. d is
the number of binary neighbours, k = n+1 and e majorises the factorial sum. -/
theorem incentive_cap {d k e a b r : ℝ} (hd : 0 ≤ d) (hk : 0 < k)
    (he : 0 < e) (ha : 0 < a)
    (rate : r ≤ e*(d+2)/(2*k)) (gain : 0 ≤ 4*a-b)
    (gap : (4*a-b)*(d+2) ≤ 18*e*a) :
    r*((4*a-b)/(4*a)) ≤ 9*e^2/(4*k) := by
  have h2 : 0 < d+2 := by positivity
  have h : (4*a-b)/(4*a) ≤ (18*e)/(4*(d+2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  calc
    _ ≤ e*(d+2)/(2*k) * (18*e/(4*(d+2))) :=
        mul_le_mul rate h (div_nonneg gain (by positivity)) (by positivity)
    _ = _ := by field_simp; ring

/-- A private loss in every mixed context can coexist with selection
for the specialist under sufficiently frequent clonal grouping. -/
theorem reversal {g c b : ℝ} (h : 0 ≤ b) (loss : b < c) (win : 2*c < g) :
    b-c < 0 ∧ 0 < g/2+b/2-c := by constructor <;> linarith

theorem share {p a b : ℝ} (hp : 0 < p) (hq : p < 1)
    (ha : 0 < a) (hb : 0 < b) :
    p < p*a/(p*a+(1-p)*b) ↔ b < a := by
  have hc : 0 < 1-p := sub_pos.mpr hq
  rw [lt_div_iff₀ (by positivity)]
  have h : p*(1-p)*b < p*(1-p)*a ↔ b < a := mul_lt_mul_iff_right₀ (mul_pos hp hc)
  constructor
  · intro hlt
    exact h.mp (by linarith)
  · intro hlt
    linarith [h.mpr hlt]

/-- The weighted probabilities refer to arrivals per elapsed local flight
time. Individual durations may depend on the microscopic trajectory. -/
theorem duration_loss {r t : ℝ} (lr : 0 ≤ r) (ur : r ≤ 3/2)
    (l : 1 ≤ t) (u : t ≤ 101/100) :
    r-3/200 ≤ r/t ∧ r/t ≤ r := by
  have pos : 0 < t := by linarith
  rw [le_div_iff₀ pos, div_le_iff₀ pos]
  constructor <;> nlinarith

/-- b and g are baseline focal and clonal advantages. b' and g' are
their analogues after changing local flight times. -/
theorem time_robust {b g b' g' : ℝ} (lo : 0 ≤ b) (hi : b ≤ 1/20)
    (win : 19/100 ≤ g) (lb : b-3/200 ≤ b') (ub : b' ≤ b+3/200)
    (lg : g-3/200 ≤ g') :
    b'-3/40 ≤ -(1/100) ∧ 1/200 ≤ (g'+b')/2-3/40 := by
  constructor <;> linarith

/-- Directed traversals sample the two endpoints of each packet edge.
There are n component roots with zero height and n-1 joining edges. -/
theorem stock_sum {I : Type} (s : Finset I) (depth : I → ℤ) :
    ∑ i ∈ s, (depth i + (depth i - 1)) =
      2 * ∑ i ∈ s, depth i - (s.card : ℤ) := by
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  ring

end
end KitContour
