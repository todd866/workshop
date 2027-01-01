import Mathlib

/-! Two sample times and an inherited pair of signed products. See SHEAR_CROSS.md.
    Codes 1..4 are xX,xY,yX,yY and 5..8 are their negatives. -/

namespace ShearCross
abbrev Form := Nat × Nat

def coeff (k j : Nat) : Int :=
  if k = j then 1 else if k = j + 4 then -1 else 0

def c (f : Form) (j : Nat) := coeff f.1 j + coeff f.2 j

def common (f : Form) (x y : Int) :=
  c f 1*x*x + (c f 2+c f 3)*x*y + c f 4*y*y

def quiet (f : Form) : Bool :=
  c f 1 == 0 && c f 4 == 0 && c f 2 + c f 3 == 0

def formList : List Form :=
  (List.range 9).flatMap fun i => (List.range 9).map (i, ·)

def edits (x : Form) : List Form := ((List.range 9).map (·, x.2)) ++
  (List.range 9).map (x.1, ·)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem classify :
    formList.length = 81 ∧
    (formList.filter quiet).length = 13 ∧
    ((formList.filter quiet).filter (fun f => c f 3 == 0)).length = 9 ∧
    ((formList.filter quiet).filter (fun f => c f 3 == 1)) = [(3,6),(6,3)] ∧
    ((formList.filter quiet).filter (fun f => c f 3 == -1)) = [(2,7),(7,2)] := by
  decide

set_option maxHeartbeats 1200000 in
theorem expose : formList.all (fun f => quiet f ||
    4 ≤ (common f 4 2).natAbs || 4 ≤ (common f 2 4).natAbs ||
    4 ≤ (common f 5 5).natAbs) = true := by decide

theorem valley : (edits (0,0)).all (fun f => f == (0,0) || !quiet f) = true := by
  decide

set_option maxHeartbeats 800000 in
theorem rescue : formList.all (fun x => (edits x).any quiet) = true := by decide

theorem route (x : Form) : (3,x.2) ∈ edits x ∧ (3,6) ∈ edits (3,x.2) := by
  constructor
  · apply List.mem_append_left
    exact List.mem_map.mpr ⟨3, by decide, rfl⟩
  · apply List.mem_append_right
    exact List.mem_map.mpr ⟨6, by decide, rfl⟩

noncomputable section

def response (a b c' d x y X Y : ℝ) := a*x*X+b*x*Y+c'*y*X+d*y*Y

theorem three_trials (a b j d : ℝ)
    (h₁ : response a b j d 4 2 4 2 = 0)
    (h₂ : response a b j d 2 4 2 4 = 0)
    (h₃ : response a b j d 5 5 5 5 = 0) :
    a = 0 ∧ d = 0 ∧ b = -j := by
  unfold response at *
  exact ⟨by linarith, by linarith, by linarith⟩

theorem unique_rule (a b j d x y X Y : ℝ)
    (h₁ : response a b j d 4 2 4 2 = 0)
    (h₂ : response a b j d 2 4 2 4 = 0)
    (h₃ : response a b j d 5 5 5 5 = 0) :
    response a b j d x y X Y = j*(y*X-x*Y) := by
  obtain ⟨rfl, rfl, rfl⟩ := three_trials a b j d h₁ h₂ h₃
  unfold response
  ring

theorem two_trials_insufficient :
    response 2 (-5) 0 2 4 2 4 2 = 0 ∧
    response 2 (-5) 0 2 2 4 2 4 = 0 ∧
    response 2 (-5) 0 2 5 5 5 5 ≠ 0 := by
  norm_num [response]

theorem common_mix (a b j d u v : ℝ) :
    (j+d)*(a*u+b*v)-(a+b)*(j*u+d*v) = (a*d-b*j)*(u-v) := by ring

theorem change_between_samples (a b j d A B J D u : ℝ) :
    (j+d)*(A*u+B*u)-(a+b)*(J*u+D*u) =
      u*((j+d)*(A+B)-(a+b)*(J+D)) := by ring

theorem unmix (s x y z : ℝ) : z+s*x*y+(-s)*x*y=z := by ring

theorem preserve (p q x y : ℝ) :
    (p*x+q*y)^2 + (p*y-q*x)^2 = (p^2+q^2)*(x^2+y^2) := by ring

theorem nonzero_cost (d : ℝ) (hd : 1/128 ≤ |d|) :
    3/10000000 ≤ 9/500*d^2/3 := by
  nlinarith [sq_abs d]

theorem margin (p u : ℝ) (hp : 10/11 ≤ p) (hu : u ≤ 1/90000) :
    1/1000 ≤ (p-u)*(7/1000) - 10*u - 12/10000 := by linarith

theorem orientation_gain (r a m : ℝ) (hr : 1/2 ≤ r) (ha : 1/2 ≤ a) (hm : 99/100 ≤ m) :
    7/1000 < r*a*m/32 := by
  have h : 1/4 ≤ r*a := by nlinarith
  nlinarith

theorem fair_sign (x : ℝ) : Real.sin x + Real.sin (-x) = 0 := by
  rw [Real.sin_neg]
  ring

theorem next_birth (m M : ℝ) (hM : 0 < M) :
    m/18 * (1/(32*M)) * (m/18) = m^2/(10368*M) := by
  field_simp
  ring

theorem transfer (m M : ℝ) (hM : 0 < M) :
    m^2/(21632*M) ≤ m^2/(10368*M) := by
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  linarith

theorem rare_threshold (p f r : ℝ) (hf : 0 < f) (hr : r < 0) :
    0 < p*f+(1-p)*r ↔ -r/(f-r) < p := by
  rw [div_lt_iff₀ (by linarith : 0 < f-r)]
  constructor <;> intro h <;> linarith

theorem contract (x s g : ℝ) (hs : 3/5 ≤ s) (ht : s ≤ 1)
    (ha : 1/2 ≤ g) (hb : g ≤ 1) :
    |x - g*(s*x)/16| ≤ (157/160)*|x| := by
  have h : 3/10 ≤ g*s := by nlinarith
  have k : g*s ≤ 1 := by nlinarith
  rw [show x - g*(s*x)/16 = (1-g*s/16)*x by ring, abs_mul,
    abs_of_nonneg (by linarith : 0 ≤ 1-g*s/16)]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg x)

end
end ShearCross
