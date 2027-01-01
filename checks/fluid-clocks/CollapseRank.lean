import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conditional spatial rank of preterminal increments. This file starts
from norm bounds and orthonormal witnesses. It does not import a fluid
existence or blowup theorem. See COLLAPSE_RANK.md for those hypotheses. -/
namespace CollapseRank
open scoped RealInnerProductSpace
noncomputable section

theorem annulus {outer inner m s : ℝ} (ho : m*s ≤ outer)
    (hi : inner ≤ m*s/2) : m*s/2 ≤ outer-inner := by linarith

theorem disjoint_radii {a r b ρ : ℝ} (ha : 0 < a) (hr : 0 < r)
    (h : ρ < b) : a*(ρ*r) < b*a*r := by
  nlinarith [mul_pos (mul_pos ha hr) (sub_pos.mpr h)]

theorem early_small {early target : ℝ} (ht : 0 ≤ target)
    (h : 4*early^2 ≤ target^2) : early ≤ target/2 := by nlinarith

theorem two_times {terminal early late gap total scale A : ℝ}
    (hT : scale ≤ terminal) (he : early ≤ scale/2) (hl : late ≤ scale/4)
    (htri : terminal ≤ early + gap + late) (hu : total ≤ 2*A)
    (hs : 0 ≤ scale) (ha : 0 < A) :
    scale/4 ≤ gap ∧ scale/(8*A)*total ≤ gap := by
  have lo : scale/4 ≤ gap := by linarith
  refine ⟨lo, le_trans ?_ lo⟩
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity : 0 < 8*A) (by norm_num : (0:ℝ) < 4)]
  nlinarith [mul_le_mul_of_nonneg_left hu hs]

/-- Pure comparison of the three scales for a hysteretic reader. -/
theorem margins {s early late : ℝ} (hs : 0 < s)
    (he : early ≤ s/2) (hl : 3*s/4 ≤ late) :
    early < 9*s/16 ∧ 9*s/16 < 11*s/16 ∧ 11*s/16 < late := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- A continuous shell reading crosses two levels in order. No monotonicity. -/
theorem two_crossings {l r a b : ℝ} {f : ℝ → ℝ} (hlr : l ≤ r)
    (hc : ContinuousOn f (Set.Icc l r)) (h₁ : f l < a)
    (h₂ : a < b) (h₃ : b < f r) :
    ∃ x y, l < x ∧ x < y ∧ y < r ∧ f x = a ∧ f y = b := by
  obtain ⟨y, ⟨hly, hyr⟩, hy⟩ :=
    intermediate_value_Icc hlr hc (show b ∈ Set.Icc (f l) (f r) from
      ⟨(h₁.trans h₂).le, h₃.le⟩)
  have hsub : Set.Icc l y ⊆ Set.Icc l r := Set.Icc_subset_Icc le_rfl hyr
  obtain ⟨x, ⟨hlx, hxy⟩, hx⟩ :=
    intermediate_value_Icc hly (hc.mono hsub) (show a ∈ Set.Icc (f l) (f y) from
      ⟨h₁.le, by rw [hy]; exact h₂.le⟩)
  refine ⟨x, y, lt_of_le_of_ne hlx ?_, lt_of_le_of_ne hxy ?_,
    lt_of_le_of_ne hyr ?_, hx, hy⟩
  · intro e
    rw [e, hx] at h₁
    exact lt_irrefl _ h₁
  · intro e
    rw [e, hy] at hx
    linarith
  · intro e
    rw [← e, hy] at h₃
    exact lt_irrefl _ h₃

theorem tick_mass {s A gap total : ℝ} (hs : 0 ≤ s) (ha : 0 < A)
    (hgap : 11*s/16 - 9*s/16 ≤ gap) (hu : total ≤ 2*A) :
    s/(16*A)*total ≤ gap := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 16*A)]
  nlinarith [mul_le_mul_of_nonneg_left hu hs,
    mul_le_mul_of_nonneg_left hgap ha.le]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n d : ℕ}

def approx (e : Fin d → E) (x : E) : E :=
  ∑ j, ⟪e j, x⟫ • e j

theorem coeff_budget {n : ℕ} {e : Fin n → E} (he : Orthonormal ℝ e) (x : E) :
    ∑ j, ⟪e j, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    (he.sum_inner_products_le (s := Finset.univ) x)

theorem fit_one {e : Fin d → E} (he : Orthonormal ℝ e) {x w : E}
    (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) {b ε : ℝ} (hε : ε ≤ b)
    (hit : b ≤ ⟪w,x⟫) (fit : ‖x-approx e x‖ ≤ ε) :
    (b-ε)^2 ≤ ∑ j, ⟪w,e j⟫ ^ 2 := by
  have err := (le_abs_self _).trans (abs_real_inner_le_norm w (x-approx e x))
  rw [inner_sub_right, hw, one_mul] at err
  have lo : b-ε ≤ ⟪w,approx e x⟫ := by linarith
  have pos : 0 ≤ b-ε := sub_nonneg.mpr hε
  have sqlo := pow_le_pow_left₀ pos lo 2
  simp only [approx, inner_sum, real_inner_smul_right] at sqlo
  have bessel := coeff_budget he x
  rw [hx, one_pow] at bessel
  refine sqlo.trans ?_
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j => ⟪e j,x⟫) (fun j => ⟪w,e j⟫)).trans ?_
  exact mul_le_of_le_one_left (Finset.sum_nonneg fun j _ => sq_nonneg _) bessel

/-- Witnesses in disjoint annuli may be orthonormal even when the
increments whose concentration they detect are highly correlated. -/
theorem rank_floor {e : Fin d → E} {w x : Fin n → E}
    (he : Orthonormal ℝ e) (hw : Orthonormal ℝ w) (hx : ∀ i, ‖x i‖ = 1)
    {b ε : ℝ} (hε : ε ≤ b) (hit : ∀ i, b ≤ ⟪w i,x i⟫)
    (fit : ∀ i, ‖x i - approx e (x i)‖ ≤ ε) :
    (n : ℝ)*(b-ε)^2 ≤ (d : ℝ) := by
  calc
    _ = ∑ _i : Fin n, (b-ε)^2 := by simp
    _ ≤ ∑ i, ∑ j, ⟪w i,e j⟫ ^ 2 :=
      Finset.sum_le_sum fun i _ => fit_one he (hx i) (hw.norm_eq_one i) hε (hit i) (fit i)
    _ = ∑ j, ∑ i, ⟪w i,e j⟫ ^ 2 := Finset.sum_comm
    _ ≤ ∑ _j : Fin d, (1 : ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      simpa only [he.norm_eq_one j, one_pow] using coeff_budget hw (e j)
    _ = _ := by simp

theorem norm_price {φ x : E} {a η : ℝ} (ha : 0 < a) (hu : ‖x‖ ≤ a)
    (hit : η ≤ |⟪φ,x⟫|) : η/a ≤ ‖φ‖ := by
  apply (div_le_iff₀ ha).mpr
  exact (hit.trans (abs_real_inner_le_norm _ _)).trans
    (mul_le_mul_of_nonneg_left hu (norm_nonneg _))

theorem fixed_budget {D L cost dt change : ℝ} (hdt : 0 < dt)
    (bound : D^2 / dt ≤ cost) (hc : cost ≤ L*change) :
    D^2 ≤ L*change*dt := (div_le_iff₀ hdt).mp (bound.trans hc)

end
end CollapseRank
