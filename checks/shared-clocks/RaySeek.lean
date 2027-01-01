import Mathlib

/-! Finite identities and margins for CLOCK_RAY_SEEK.md. No ODE or
hardware implementation is assumed by the algebra here. -/
namespace RaySeek
noncomputable section
open Real Finset

def Signed (a : ℝ) : Prop := a = 1 ∨ a = -1

def pick (x : ℝ) : ℝ := if 1/9 < x then 1 else if x < -(1/9) then -1 else 0

theorem triple (a b c : ℝ) (ha : Signed a) (hb : Signed b) (hc : Signed c)
    (z : ℝ) (hz : |z-(a+b+c)/17| ≤ 1/50) :
    4*pick z = a+b+c+a*b*c ∧
    (a+b+c)^2 = 1+8*(pick z)^2 ∧
    (pick z = 0 ∨ Signed (pick z)) := by
  rw [abs_le] at hz
  unfold pick Signed
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    split_ifs <;> first | (norm_num; done) | exfalso; linarith

theorem four_responses {I : Type*} [Fintype I] (g t : I → ℝ)
    (n : Fintype.card I = 16) (total : ∑ j, t j ^ 2 = 48)
    (each : ∀ j, t j ^ 2 = 1 + 8 * (g j)^2) :
    ∑ j, g j ^ 2 = 4 := by
  simp_rw [each, sum_add_distrib, ← mul_sum] at total
  simp [n] at total
  linarith

theorem return_signal {I : Type*} [Fintype I] [DecidableEq I]
    (H : I → I → ℝ) (h g : I → ℝ) (i : I)
    (gram : ∀ l, ∑ j, H i j*H l j = if i=l then 16 else 0)
    (match_h : ∀ j, 4*g j = ∑ l, h l * H l j) :
    (∑ j, H i j * (g j/4)) = h i := by
  have a : 16 * (∑ j, H i j * (g j/4)) = 16*h i := by
    calc
      _ = ∑ j, H i j * (4*g j) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        ring
      _ = ∑ l, h l * ∑ j, H i j * H l j := by
        simp_rw [match_h, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro l _
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by simp [gram, mul_ite, mul_comm]
  linarith

theorem echo (u v w drift src a b c : ℝ)
    (before : v-u=drift-(b-a)/17)
    (after : w-v=drift-(c-b-src)/17) :
    w-2*v+u = (src-(c-2*b+a))/17 := by linarith

theorem echo_error (a b c : ℝ) (ha : |a| ≤ 16/1000)
    (hb : |b| ≤ 16/1000) (hc : |c| ≤ 16/1000) :
    |(c-2*b+a)/17| ≤ 1/250 := by
  rw [abs_le] at *
  constructor <;> linarith

theorem read_margin (z phase target : ℝ)
    (sensor : |z-sin phase| ≤ 1/100) (echo_bound : |phase-target| ≤ 1/250)
    (small : |phase| ≤ 1/5) : |z-target| ≤ 1/50 := by
  have cubic : |sin phase-phase| ≤ 1/500 := by
    rw [abs_sub_comm]
    have h := Real.abs_sub_sin_le phase
    have hh := pow_le_pow_left₀ (abs_nonneg phase) small 3
    linarith
  rw [abs_le] at sensor echo_bound cubic ⊢
  constructor <;> linarith

theorem reverse_pick (s z : ℝ) (hs : s = 0 ∨ Signed s)
    (hz : |z-s/17| ≤ 1/50) :
    (if 3/100 < z then (1:ℝ) else if z < -(3/100) then -1 else 0) = s := by
  rw [abs_le] at hz
  rcases hs with rfl|rfl|rfl <;> split_ifs <;> first | rfl | exfalso; linarith

theorem switch_route (d obs : ℝ) (hd : |d| ≤ 2/5)
    (ho : |obs-cos d| ≤ 1/100) : 9/10 < obs := by
  have hsq := sq_le_sq.mpr (hd.trans (le_abs_self _))
  rw [abs_le] at ho
  nlinarith [@Real.one_sub_sq_div_two_le_cos d]

theorem delay_detect (phase obs : ℝ) (hobs : |obs-(1-cos phase)/2| ≤ 1/1000)
    (h : obs ≥ 994/1000) : cos phase ≤ -(986/1000) := by
  rw [abs_le] at hobs
  linarith

theorem delay_exists (phase obs : ℝ)
    (hobs : |obs-(1+cos phase)/2| ≤ 1/1000) (h : |phase| ≤ 1/10) :
    obs ≥ 994/1000 := by
  rw [abs_le] at hobs
  have hsq := sq_le_sq.mpr (h.trans (le_abs_self _))
  nlinarith [@Real.one_sub_sq_div_two_le_cos phase]

theorem certified (phase obs : ℝ)
    (hp : |phase| ≤ π) (ho : |obs-(1+cos phase)/2| ≤ 1/1000)
    (ht : obs ≥ 994/1000) : |phase| < 1/5 := by
  by_contra! hn
  have hm := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ) ≤ 1/5) hp hn
  rw [Real.cos_abs, show (1:ℝ)/5 = 2*(1/10) by norm_num,
    Real.cos_two_mul'] at hm
  rw [abs_le] at ho
  have hs := Real.sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 1/10)
  nlinarith [Real.sin_sq_add_cos_sq (1/10), sq_nonneg (sin (1/10)-99/1000)]

theorem budget (J : ℝ) (h : (81920-1024-1)*(86/100) ≤ J) :
    67584+1024 < J := by linarith

theorem triple_band (x y z w : ℝ)
    (a : 11/4 ≤ x ∧ x ≤ 13/4)
    (b : 11/4 ≤ y ∧ y ≤ 13/4)
    (c : 11/4 ≤ z ∧ z ≤ 13/4) (d : |w| ≤ 13/4) :
    4 ≤ x+y+z+w ∧ x+y+z+w ≤ 24 := by
  rw [abs_le] at d
  constructor <;> linarith

theorem signed_completion (a b c z : ℝ) (ha : Signed a) (hb : Signed b)
    (hc : Signed c) (hz : |z-(a+b+c)/17| ≤ 1/50) :
    4*pick z - (a+b+c) = a*b*c := by
  linarith [(triple a b c ha hb hc z hz).1]

theorem odds : 16*15*14*8 = (1120:ℕ)*4*6 := by decide

end
end RaySeek
