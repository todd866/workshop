import Mathlib

namespace RayIsland
noncomputable section

inductive Phase | a | b | c | d
open Phase

def nextP : Phase → Phase
  | a => b | b => c | c => d | d => a

def center : Phase → ℝ
  | a => -44 | b => -16 | c => 16 | d => 44

def wrap (z : ℝ) := if z < -105/2 then z+105 else if 105/2 ≤ z then z-105 else z

def step (p : ℝ × ℝ) := (p.2, wrap (7*p.2/4-p.1))

def energy (e f : ℝ) := e^2+f^2-7*e*f/4

def inside (i : Phase) (p : ℝ × ℝ) :=
  energy (p.1-center i) (p.2-center (nextP i)) < 10

theorem conserved (e f : ℝ) : energy f (7*f/4-e) = energy e f := by
  unfold energy
  ring

theorem guard (e f : ℝ) (h : energy e f < 10) : -7 < e ∧ e < 7 := by
  unfold energy at h
  constructor <;> nlinarith [sq_nonneg (8*f-7*e)]

theorem flipped (e f : ℝ) : energy e f = energy f e := by
  unfold energy
  ring

theorem seed (e f : ℝ) (h : |e| < 3/2) (g : |f| < 3/2) : energy e f < 10 := by
  unfold energy
  obtain ⟨l,r⟩ := abs_lt.mp h
  obtain ⟨s,t⟩ := abs_lt.mp g
  nlinarith [sq_nonneg (e+f)]

theorem branch (i : Phase) (z : ℝ) (h : -7 < z ∧ z < 7) :
    wrap (7*center (nextP i)/4-center i+z) = center (nextP (nextP i))+z := by
  cases i <;> norm_num [center, nextP, wrap] <;> split_ifs <;> linarith

theorem invariant (i : Phase) (p : ℝ × ℝ) (h : inside i p) :
    inside (nextP i) (step p) := by
  let e := p.1-center i
  let f := p.2-center (nextP i)
  have he : energy f (7*f/4-e) < 10 := by rw [conserved]; exact h
  have hg := guard _ _ (show energy (7*f/4-e) f < 10 by rw [flipped]; exact he)
  have hb := branch i (7*f/4-e) hg
  rw [show 7*center (nextP i)/4-center i+(7*f/4-e) = 7*p.2/4-p.1 by unfold e f; ring] at hb
  simp only [inside, step, hb, add_sub_cancel_left]
  exact he

theorem same_sign (i : Phase) (p : ℝ × ℝ) (h : inside i p) :
    (0 < p.1 ↔ 0 < center i) := by
  unfold inside at h
  have g := guard _ _ h
  cases i <;> norm_num [center] at g ⊢ <;> linarith

theorem forever (i : Phase) (p : ℝ × ℝ) (h : inside i p) (n : ℕ) :
    inside (nextP^[n] i) (step^[n] p) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact invariant _ _ ih

theorem record (i : Phase) (p : ℝ × ℝ) (h : inside i p) (n : ℕ) :
    (0 < (step^[n] p).1 ↔ 0 < center (nextP^[n] i)) :=
  same_sign _ _ (forever i p h n)

theorem short_after_long (a b t : ℝ) (hp : b+5/7*a ≤ 0) (hj : a+b ≤ 2)
    (ht : t ≤ 10*(a+b)-2*(69/100)*(9/10)/(1-(9/10)^2)) :
    b*(1+9/10+(9/10)^3)+a*(9/10)^2 -
    (69/100)*(1+(9/10)^2+(9/10)^3) + (9/10)^4*t < -39/100 := by
  linarith

theorem surplus : (0:ℝ) < (7*(9/10)^2-5)*(1-(9/10)^2) -
    (69/1000)*(1+(9/10)^2) := by norm_num

theorem seed_share : (4:ℝ)*3^2/105^2 = 4/1225 := by norm_num

end
end RayIsland
