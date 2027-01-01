import Mathlib

/-! The six-site local contact graph, a hitting-time certificate, and scalar
bounds used in SHEAR_PAIR.md. Code 6 means a detached contact. -/
namespace ShearPair

abbrev Site := Nat × Nat

def actions (i j : Nat) : List Nat :=
  if i = 6 then (if j = 6 then List.range 6 else [j])
  else [(i+5)%6, (i+1)%6] ++ (if j = 6 ∨ i = j then [6] else [])

def nextSites (s : Site) : List Site :=
  (actions s.1 s.2).map (fun a => (a,s.2)) ++
  (actions s.2 s.1).map (fun b => (s.1,b))

def full (s : Site) : Bool := s.1 < 6 && s.2 < 6

def dist (s : Site) := min s.1 (6-s.1) + (max s.2 3 - min s.2 3)

-- Neutral mean multiplied by 94, divided by founder count.
def potential (s : Site) : Nat :=
  let rows := #[
    #[20688,18864,13536,0,13536,18864,21798],
    #[20838,20478,17289,13536,16863,19626,21756],
    #[21432,21237,20478,18864,19626,20811,21756],
    #[21714,21432,20838,20688,20838,21432,21798],
    #[21432,20811,19626,18864,20478,21237,21756],
    #[20838,19626,16863,13536,17289,20478,21756],
    #[21798,21756,21756,21798,21756,21756,21864]]
  (rows[s.1]?.getD #[])[s.2]?.getD 0

def localCheck (s : Site) : Bool :=
  let ns := nextSites s
  ns.length ≤ 12 && decide ns.Nodup &&
    (ns.all fun t => t.1 < 7 && t.2 < 7 && (nextSites t).contains s &&
      (!(full s && full t) ||
        (dist t < dist s && potential t < potential s) ||
        (dist s < dist t && potential s < potential t))) &&
    potential s ≤ 21864 &&
    (if s = (0,3) then potential s == 0
     else (ns.length * potential s == 1128 + (ns.map potential).sum))

def rowCheck (i : Nat) := (List.range 7).all fun j => localCheck (i,j)

set_option maxHeartbeats 800000 in
theorem graph : (List.range 7).all rowCheck = true := by decide

theorem every_site (i j : Nat) (hi : i < 7) (hj : j < 7) : localCheck (i,j) = true := by
  exact List.all_eq_true.mp (List.all_eq_true.mp graph i (List.mem_range.mpr hi)) j
    (List.mem_range.mpr hj)

theorem first_pair : potential (6,6) = 21864 ∧ potential (0,3) = 0 ∧
    (nextSites (0,3)).length = 4 := by decide

theorem edges :
    ((List.range 7).map fun i =>
      ((List.range 7).map fun j => (nextSites (i,j)).length).sum).sum = 216 := by decide

noncomputable section

theorem command (r s : ℝ) : (r-s)^2+(r+s)^2=2*(r^2+s^2) := by ring

theorem reverse (r s : ℝ) : ((r+s)+(r-s))/2=r ∧ ((r+s)-(r-s))/2=s := by
  constructor <;> ring

theorem common_mode (r s d : ℝ) : (r+d)-(s+d) = r-s := by ring

theorem step_size (p w c : ℝ) (hp : 10/11 ≤ p) (hw : 3/64 ≤ w)
    (hc : c ≤ 3/2560) : 1/800 ≤ p*w/16-c := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hw)]

theorem finite_margin (z v : ℝ) (hv : 1/800 ≤ v)
    (he : |z-v| ≤ 1/4000) : 1/1000 ≤ z := by
  linarith [(abs_le.mp he).1]

theorem correction (a b r : ℝ) (lo : 7/10 ≤ a) (hi : a ≤ 5/4)
    (rl : 3/5 ≤ r) (rh : r ≤ 1) (hb : b = 1-a*r/16) :
    0 < b ∧ b ≤ 39/40 := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ r by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr rl)]

theorem orientation (p r : ℝ) (hp : p^2+r^2=1)
    (ha : |r| ≤ p) (hpr : 2*p*|r| ≤ 1/2) :
    (7/10 : ℝ) ≤ p-|r| ∧ p+|r| ≤ 5/4 := by
  have g : p^2+|r|^2=1 := by rwa [sq_abs]
  have h : 0 ≤ p-|r| := sub_nonneg.mpr ha
  constructor <;> nlinarith [abs_nonneg r, sq_nonneg (p-|r|)]

theorem paid (w c : ℝ) (hw : 9/10/16-1/512 ≤ w)
    (hc : c ≤ 3/2560) : 1/20 ≤ w-c := by linarith

theorem fast_edge (q p a b : ℝ) (h : (a ≤ b ∧ q ≤ p) ∨ (b ≤ a ∧ p ≤ q)) :
    p*(a-b) ≤ q*(a-b) := by
  rcases h with h|h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]

theorem drift (M U V : ℝ) (hm : 0 < M) (hu : U=1128)
    (hv : U/M ≤ V) : 1 ≤ V*M/(12*94) := by
  rw [div_le_iff₀ hm] at hv
  linarith

theorem contraction (x z e : ℝ) (x0 : 0 ≤ x) (h : |z| ≤ (39/40)*x+x/80+e) :
    |z| ≤ (79/80)*x+e ∧ 0 ≤ 79/80*x := by
  constructor <;> linarith

theorem persistent (x : ℕ → ℝ) (e : ℝ)
    (h : ∀ k, |x (k+1)| ≤ (79/80)*|x k|+e) (k : ℕ) :
    |x k| ≤ (79/80:ℝ)^k*(|x 0|-80*e)+80*e := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    linarith only [h k, ih]

theorem terminal_sum (T : ℕ) (w p : ℕ → ℝ)
    (h : ∀ i, p i ≤ w i-w (i+1)) (hw : 0 ≤ w T) :
    ∑ i ∈ Finset.range T, p i ≤ w 0 := by
  calc
    _ ≤ ∑ i ∈ Finset.range T, (w i-w (i+1)) :=
      Finset.sum_le_sum fun i _ => h i
    _ = w 0-w T := Finset.sum_range_sub' w T
    _ ≤ _ := sub_le_self _ hw

theorem empty_wait (M a b : ℝ) (p : a = M+b) (q : b = 6*M+a/2) :
    a = 14*M := by linarith

theorem high_margin (d M v : ℝ) (hd : 1/1000 ≤ d) (hm : 12 ≤ M)
    (hv : (M-1)*d ≤ v) : M/1100 ≤ v := by
  nlinarith [mul_nonneg (show 0 ≤ M-1 by linarith) (sub_nonneg.mpr hd)]

theorem partial_loss (M f : ℝ) (hm : 12 ≤ M) (hf : 0 < f) :
    -(M-1)*f < 0 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) hf.le]

theorem finished_invasion (p w c f : ℝ) (hp : 10/11 ≤ p) (hw : 67/2560 ≤ w)
    (hc : c ≤ 3/2560) (hf : f ≤ 1/100) :
    1/500 ≤ p*w-c-2*f := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hw)]

theorem finished_rise (a b : ℝ) (ha : 9/10 ≤ a) (hb : b ≤ 1/16) :
    67/2560 ≤ (a-b)/32 := by linarith

theorem charged_gap (M w c f : ℝ) (hM : 12 ≤ M)
    (hw : 1/20 ≤ w-c) (hc : c ≤ 3/2560) (hf : f ≤ 1/100) :
    M/1000 ≤ (M-2)/2*w-(M-1)*(c+2*f) := by
  have a := mul_nonneg (show 0 ≤ M-2 by linarith) (sub_nonneg.mpr hw)
  have b := mul_nonneg (show 0 ≤ M by linarith) (sub_nonneg.mpr hc)
  have d := mul_nonneg (show 0 ≤ M-1 by linarith) (sub_nonneg.mpr hf)
  nlinarith

theorem two_fees (a b r t y : ℝ) (hr : 0 < r)
    (ratio : t = y*r)
    (blank : r*(a-b) = 1) (single : r*b+t*(b-a) = 12) :
    a = (13+y)/r := by
  rw [eq_div_iff hr.ne']
  rw [ratio] at single
  linear_combination (1+y)*blank + single

theorem two_barriers (a r y : ℝ) (hr : 0 < r) (hy : 0 ≤ y)
    (p : r*y ≤ 1) (h : a = (13+y)/r) : y^2 ≤ a := by
  rw [h, le_div_iff₀ hr]
  nlinarith [mul_le_mul_of_nonneg_left p hy]

end
end ShearPair
