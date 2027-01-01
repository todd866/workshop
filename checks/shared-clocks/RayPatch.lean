import Mathlib

/- Two-founder, three-site settlement. The event ordering comes from the
   mechanical intervals, with an explicit extra installation cost for H. -/
namespace RayPatch
noncomputable section

def blocked (v : ℝ) : ℝ := (1-v)/3
def missTwo (v : ℝ) : ℝ := (1-v)/2
def vacant (v : ℝ) : ℝ := (1-v)^2*(4+v)/12
def twice (v : ℝ) : ℝ := (1-v)*(2+v)/6
def balance (v : ℝ) : ℝ := v^3 - 9*v + 2

theorem orderFromDelays (i₁ i₂ h₁ h₂ h₃ : ℝ)
    (ia : i₁ ≤ 408) (ib : 1102 ≤ i₂) (ic : i₂ ≤ 1104)
    (ha : 504 ≤ h₁) (hb : h₁ ≤ 527)
    (hc : 1130 ≤ h₂) (hd : h₂ ≤ 1212) (he : 3167 ≤ h₃) :
    i₁ < h₁ ∧ h₁ < i₂ ∧ i₂ < h₂ ∧ h₂ < h₃ := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem mixedTree (v : ℝ) :
    (1-blocked v)*missTwo v = twice v := by
  unfold blocked missTwo twice
  ring

theorem independentTree (v : ℝ) :
    blocked v*missTwo v + (1-blocked v)*(missTwo v)^2 = vacant v := by
  unfold blocked missTwo vacant
  ring

theorem localLoss (v : ℝ) (hv : 0 ≤ v) :
    1 + twice v < 2 - twice v := by
  unfold twice
  nlinarith [sq_nonneg v]

theorem vacancyFalls (u v : ℝ) (hu : 0 ≤ u) (hv : v ≤ 1) (h : u < v) :
    vacant v < vacant u := by
  have v2 : v^2 ≤ 1 := by nlinarith
  have u2 : u^2 ≤ 1 := by nlinarith
  have uv : u*v ≤ 1 := by nlinarith [sq_nonneg (u-v)]
  have hp : 0 < 7-2*(u+v)-(u^2+u*v+v^2) := by linarith
  unfold vacant
  linarith [mul_pos (sub_pos.mpr h) hp]

def offspringH (a b y : ℝ) : ℝ := 3*a+b+y
def offspringI (c b z y : ℝ) : ℝ := 3*c-z+2*b-y

/-- y counts two-win mixed H parents and z counts vacancies in II patches.
    x is the starting share of H individuals. The identity is pathwise. -/
theorem price (a b c x y z : ℝ) (hx : 2*x*(a+b+c) = 2*a+b) :
    offspringH a b y - x*(offspringH a b y + offspringI c b z y) =
      (y-b/2) + x*z := by
  unfold offspringH offspringI
  linarith

theorem balancedTest (a b v : ℝ) :
    offspringI a b (a*vacant v) (b*twice v) < offspringH a b (b*twice v) ↔
    b*(1-2*twice v) < a*vacant v := by
  unfold offspringH offspringI
  constructor <;> intro h <;> linarith

theorem realisedReversal (a b y z : ℝ) :
    (y < b/2 ∧ offspringI a b z y < offspringH a b y) ↔
    2*y < b ∧ b < 2*y+z := by
  unfold offspringH offspringI
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem balancedMargin (v : ℝ) :
    offspringH 2 1 (twice v) - offspringI 2 1 (2*vacant v) (twice v) =
      balance v / 6 := by
  unfold offspringH offspringI twice vacant balance
  ring

theorem marginFalls (u v : ℝ) (hu : 0 ≤ u) (hv : v ≤ 1) (h : u < v) :
    balance v < balance u := by
  have hp : 0 < 9-(u^2+u*v+v^2) := by nlinarith [sq_nonneg (u-v)]
  unfold balance
  linarith [mul_pos (sub_pos.mpr h) hp]

theorem rootBounds : 0 < balance (223462/1000000) ∧
    balance (223463/1000000) < 0 := by
  norm_num [balance]

theorem uniqueCrossing :
    ∃! v : ℝ, v ∈ Set.Icc (0:ℝ) 1 ∧ balance v = 0 := by
  have hc : Continuous balance := by unfold balance; fun_prop
  obtain ⟨v, hv, hz⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (balance 1) (balance 0) by
      norm_num [balance])
  refine ⟨v, ⟨hv,hz⟩, ?_⟩
  rintro u ⟨hu,hu0⟩
  rcases lt_trichotomy u v with h|h|h
  · linarith [marginFalls _ _ hu.1 hv.2 h]
  · exact h
  · linarith [marginFalls _ _ hv.1 hu.2 h]

theorem increasedOccupancy (u v : ℝ) (hu : 0 ≤ u) (hv : v ≤ 1) (h : u < v) :
    15-2*vacant u < 15-2*vacant v := by
  linarith [vacancyFalls u v hu hv h]

theorem blind (a b : ℝ) :
    offspringI a b (a*vacant 0) (b*twice 0) < offspringH a b (b*twice 0) ↔ b < a := by
  rw [balancedTest]
  norm_num [twice,vacant]

theorem completeFeedback : vacant 1 = 0 ∧ twice 1 = 0 := by
  norm_num [vacant,twice]

theorem arithmeticControls :
    (1+twice 0) / 3 = 4/9 ∧
    (7+twice 0) / (15-2*vacant 0) = 22/43 ∧
    (7+twice (1/2)) / (15-2*vacant (1/2)) = 346/711 ∧
    (7+twice 1) / (15-2*vacant 1) = 7/15 := by
  norm_num [twice,vacant]

/-- First argument is the paired founder's response probability. -/
def doubleChance (h i : ℝ) : ℝ := (1-blocked h)*missTwo i

theorem privateGain (h i δ : ℝ) :
    doubleChance (h+δ) i - doubleChance h i = δ*(1-i)/6 ∧
    (2-doubleChance h (i+δ)) - (2-doubleChance h i) = δ*(2+h)/6 := by
  unfold doubleChance blocked missTwo
  constructor <;> ring

theorem publicLoss (u v : ℝ) (hu : 0 ≤ u) (h : u < v) :
    twice u - twice v = (v-u)*(1+u+v)/6 ∧ twice v < twice u := by
  have he : twice u - twice v = (v-u)*(1+u+v)/6 := by unfold twice; ring
  refine ⟨he, sub_pos.mp ?_⟩
  rw [he]
  exact div_pos (mul_pos (sub_pos.mpr h) (by linarith)) (by norm_num)

end
end RayPatch
