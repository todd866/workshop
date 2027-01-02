import Unification.WholeHyperbolic
import Unification.Rivals.EntanglementSpacetime

noncomputable section
namespace CutPrice
open Unification.WholeHyperbolic WeightedStar
open Unification.Rivals.EntanglementSpacetime
open Finset

def cut (S : WeightedStar 3) (B : Finset (Fin 3)) :=
  S.toGraph.minCut (leafSet B) (leafSet Bᶜ) (leafSet_disjoint_compl B)

def price (S : WeightedStar 3) := S.cyclePerimeter / S.harmonicRate

theorem boundary {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (H : HolographicBipartiteModel A B) (S : WeightedStar 3) (i : Fin 3)
    (link : H.bulkArea = cut S {i}) :
    4 * H.G_N * H.ħ * H.entanglementEntropy = min (S.arm i) (S.totalWeight - S.arm i) := by
  rw [← rt_area_eq, link, cut, bipartition_minCut_eq, sum_singleton]
  have h := sum_add_sum_compl ({i} : Finset (Fin 3)) S.arm
  rw [sum_singleton] at h
  unfold totalWeight
  rw [← h, add_sub_cancel_left]

theorem recover (S : WeightedStar 3) (i : Fin 3)
    (h : 2 * S.arm i ≤ S.totalWeight) : cut S {i} = S.arm i := by
  rw [cut, bipartition_minCut_eq, sum_singleton, min_eq_left]
  have e := sum_add_sum_compl ({i} : Finset (Fin 3)) S.arm
  rw [sum_singleton] at e
  unfold totalWeight at h
  linarith

theorem equalCuts (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (min a (b+c) = min b (a+c) ∧ min b (a+c) = min c (a+b)) ↔
      a = b ∧ b = c := by
  constructor
  · simp only [min_def]
    split_ifs <;> intro h <;> constructor <;> linarith
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

theorem equalPrice (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    price (mkTripodStar a b c ha hb hc) = 9/4 ↔ a = b ∧ b = c := by
  let S := mkTripodStar a b c ha hb hc
  have hp : 0 < S.harmonicRate := (S.harmonicRate_bounds (by decide)).2.2.1
  change S.cyclePerimeter / S.harmonicRate = _ ↔ _
  rw [div_eq_iff hp.ne']
  norm_num [S, cyclePerimeter, harmonicRate, totalWeight, effResistance, Fin.sum_univ_succ,
    mkTripodStar, Matrix.cons_val]
  constructor
  · intro e
    have h : 9 / (a⁻¹ + (b⁻¹ + c⁻¹)) = a + b + c := by
      rw [div_eq_mul_inv]; linarith
    rw [div_eq_iff (by positivity)] at h
    field_simp at h
    have h1 := mul_nonneg ha.le (sq_nonneg (b-c))
    have h2 := mul_nonneg hb.le (sq_nonneg (a-c))
    have h3 := mul_nonneg hc.le (sq_nonneg (a-b))
    have e1 : a*(b-c)^2 = 0 := by nlinarith only [h,h1,h2,h3]
    have e3 : c*(a-b)^2 = 0 := by nlinarith only [h,h1,h2,h3]
    constructor
    · nlinarith [(mul_eq_zero.mp e3).resolve_left hc.ne']
    · nlinarith [(mul_eq_zero.mp e1).resolve_left ha.ne']
  · rintro ⟨rfl,rfl⟩
    field_simp
    ring

theorem diagnostic (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let S := mkTripodStar a b c ha hb hc
    price S = 9/4 ↔ cut S {0} = cut S {1} ∧ cut S {1} = cut S {2} := by
  intro S
  have single (i : Fin 3) : cut S {i} = min (S.arm i) (S.totalWeight - S.arm i) := by
    rw [cut, bipartition_minCut_eq, sum_singleton]
    have h := sum_add_sum_compl ({i} : Finset (Fin 3)) S.arm
    rw [sum_singleton] at h
    unfold totalWeight
    rw [← h, add_sub_cancel_left]
  rw [single, single, single]
  have hw : S.totalWeight = a+b+c := by
    norm_num [S, totalWeight, Fin.sum_univ_succ, mkTripodStar, Matrix.cons_val, add_assoc]
  rw [hw]
  change price (mkTripodStar a b c ha hb hc) = 9/4 ↔
    min a (a+b+c-a) = min b (a+b+c-b) ∧ min b (a+b+c-b) = min c (a+b+c-c)
  rw [show a+b+c-a = b+c by ring, show a+b+c-b = a+c by ring, add_sub_cancel_right,
    equalCuts a b c ha hb hc, equalPrice a b c ha hb hc]

theorem gap (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : b+c ≤ a) : price (mkTripodStar a b c ha hb hc) ≤ 20/9 := by
  let S := mkTripodStar a b c ha hb hc
  have hp : 0 < S.harmonicRate := (S.harmonicRate_bounds (by decide)).2.2.1
  change S.cyclePerimeter / S.harmonicRate ≤ _
  rw [div_le_iff₀ hp]
  have hh : 10 ≤ (a+b+c)*(a⁻¹+b⁻¹+c⁻¹) := by
    field_simp
    nlinarith only [mul_nonneg (show 0 ≤ 9*a-(b+c) by linarith) (sq_nonneg (b-c)),
      mul_nonneg (mul_nonneg (show 0 ≤ b+c by positivity) (sub_nonneg.mpr h))
        (show 0 ≤ 4*a-(b+c) by linarith)]
  have hR : 10 * (a⁻¹+b⁻¹+c⁻¹)⁻¹ ≤ a+b+c := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact hh
  simp only [S, cyclePerimeter, harmonicRate, totalWeight, effResistance, Fin.sum_univ_succ,
    mkTripodStar]
  norm_num [Matrix.cons_val]
  rw [add_assoc] at hR
  linarith only [hR]

def star (a : ℝ) (ha : 0 < a) := mkTripodStar a 1 1 ha one_pos one_pos

theorem same (a : ℝ) (ha : 0 < a) (h : 2 ≤ a) :
    cut (star a ha) = cut (star 2 (by norm_num)) := by
  funext B
  rw [cut, cut, bipartition_minCut_eq, bipartition_minCut_eq]
  have expand (f : Fin 3 → ℝ) (A : Finset (Fin 3)) :
      ∑ i ∈ A, f i = ∑ i : Fin 3, if i ∈ A then f i else 0 := by
    rw [← sum_filter]; simp
  rw [expand _ B, expand _ Bᶜ, expand (star 2 (by norm_num)).arm B,
    expand (star 2 (by norm_num)).arm Bᶜ]
  simp only [Fin.sum_univ_succ, mem_compl, star, mkTripodStar]
  by_cases e : (0 : Fin 3) ∈ B <;> by_cases f : (1 : Fin 3) ∈ B <;>
    by_cases g : (2 : Fin 3) ∈ B <;> norm_num [Matrix.cons_val, e, f, g] <;>
    linarith

theorem values :
    price (star 1 one_pos) = 9/4 ∧ price (star 2 (by norm_num)) = 20/9 ∧
    price (star 3 (by norm_num)) = 35/16 := by
  norm_num [price, star, cyclePerimeter, harmonicRate, totalWeight, effResistance,
    Fin.sum_univ_succ, mkTripodStar, Matrix.cons_val]

theorem obstruction : ¬ ∃ f : (Finset (Fin 3) → ℝ) → ℝ,
    ∀ S : WeightedStar 3, f (cut S) = price S := by
  rintro ⟨f,h⟩
  have e := h (star 3 (by norm_num))
  rw [same 3 _ (by norm_num), h, values.2.1, values.2.2] at e
  norm_num at e

end CutPrice
