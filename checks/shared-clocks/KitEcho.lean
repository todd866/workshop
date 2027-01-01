import KitNeighbours

/-! Continuing packet transfer. A two-contact echo, a blind timer bound
and selection by local work. See KIT_ECHO.md for the physical assumptions. -/
namespace KitEcho
open KitNeighbours

def turn (c s x y : ℝ) := (c*x-s*y, s*x+c*y)

theorem conservative (c s x y : ℝ) (h : c^2+s^2 = 1) :
    (turn c s x y).1^2 + (turn c s x y).2^2 = x^2+y^2 ∧
    turn c (-s) (turn c s x y).1 (turn c s x y).2 = (x,y) := by
  simp only [turn, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (x^2+y^2)*h
  · linear_combination x*h
  · linear_combination y*h

theorem echo (u : ℝ) (h : u^2 = 1/2) :
    (turn u u 1 0).1^2 = 1/2 ∧ (turn u (-u) 1 0).1^2 = 1/2 ∧
    turn u (-u) (turn u u 1 0).1 (turn u u 1 0).2 = (1,0) ∧
    turn u u (turn u u 1 0).1 (turn u u 1 0).2 = (0,1) := by
  simp only [turn, Prod.mk.injEq]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

-- Twice the selection contrast attributed to the sender. At the three
-- possible cyclic offsets the same proposed send is isolated, early, late.
def orderScore (single early late : Bool) (compatible : Bool) : ℤ :=
  (if single then -1 else 0) +
  (if late then -1 else if early && compatible then 6 else 0) -
  (if early then 4 else 0)

theorem best_order :
    ∀ a b c : Bool,
    (orderScore a b c true ≤ 2 ∧ (orderScore a b c true = 2 ↔
        a = false ∧ b = true ∧ c = false)) ∧
    (orderScore a b c false ≤ 0 ∧ (orderScore a b c false = 0 ↔
        a = false ∧ b = false ∧ c = false)) := by decide

def blindSum (same : Bool) : List Bool → Bool → ℤ
  | [], _ => 0
  | a::xs, last =>
    let b := xs.headD last
    (if a then -2 + (if same && !b then 2 else -4) else 0) + blindSum same xs last

theorem no_private_gain (same : Bool) (w : List Bool) (last : Bool) :
    blindSum same w last ≤ 0 := by
  induction w with
  | nil => simp [blindSum]
  | cons a xs ih =>
    rw [blindSum]
    cases a <;> cases same <;> cases xs.headD last <;> simp_all <;> omega

-- Code 81 sends at the first of a double move on both ports. Its two
-- orientation bits differ. A reflected copy has code 145.
def bitAt (x b : ℕ) : ℤ := ↑(x / 2^b % 2)

def gift (x y s : ℕ) : ℤ :=
  3*bitAt x (3*s+(1-s)) +
  (if bitAt x (3*s+2) = 1 then 3 else
    if bitAt x (6+s) = bitAt y (7-s) then 0 else 6*bitAt x (4*s))

def kept (x : ℕ) : ℤ :=
  12-2*(bitAt x 0+bitAt x 1+bitAt x 2+bitAt x 3+bitAt x 4+bitAt x 5)
def work (l x r : ℕ) := kept x + gift l x 0 + gift r x 1
def twiceBoundary (x y : ℕ) := work y x x + work x x y
def outer (x y : ℕ) := 72 + 2*(work y x y - work y y y)
def bulk (x y : ℕ) := 72 + twiceBoundary x y - 2*work y y y
def inner (x y : ℕ) := 72 + twiceBoundary x y - twiceBoundary y x

-- ((up,down) at block sizes 1, 2, interior, n-2, n-1).
def run (x y : ℕ) (k : ℕ) : Weights :=
  (outer x y,72)::(bulk x y,inner y x)::
  (List.replicate k (bulk x y,bulk y x) ++
    [(inner x y,bulk y x),(72,outer y x)])

def exceeds (x y k : ℕ) : Bool :=
  let t := result (run x y k)
  decide (t.2 < ((k:ℤ)+5)*t.1)

def slope (x y : ℕ) : ℤ :=
  let a := outer x y
  let u := bulk x y
  let d := bulk y x
  (u-d)*(a+72)*u + u*72*inner y x

def good (x y : ℕ) : Prop :=
  let a := outer x y
  let u := bulk x y
  let d := bulk y x
  0 < a ∧ 0 < d ∧ d < u ∧ 0 < inner x y ∧ 0 < inner y x ∧ 0 < outer y x ∧
    slope x y ≤ (32*(u-d)+u)*a*u ∧ exceeds x y 27 = true

instance (x y : ℕ) : Decidable (good x y) := by unfold good; infer_instance

set_option maxHeartbeats 6500000 in
theorem cases32 : ∀ y : Fin 256, y.val ≠ 81 → y.val ≠ 145 → good 81 y.val := by
  decide +kernel

theorem below32 : exceeds 81 147 26 = false ∧ exceeds 81 153 26 = false := by
  decide +kernel

def rest (x y k : ℕ) : Weights :=
  List.replicate k (bulk x y,bulk y x) ++
    [(inner x y,bulk y x),(72,outer y x)]

theorem recurrence (x y k : ℕ) :
    (result (run x y (k+1))).1 = bulk x y * (result (run x y k)).1 ∧
    (result (run x y (k+1))).2 = bulk y x * (result (run x y k)).2 +
      slope x y * (result (rest x y k)).1 := by
  simp only [run, rest, slope, List.replicate_succ, List.cons_append, result]
  constructor <;> ring

theorem bigger (x y : ℕ) (g : good x y) (k : ℕ) (hk : 27 ≤ k) :
    (result (run x y k)).2 < ((k:ℤ)+5)*(result (run x y k)).1 := by
  obtain ⟨ha,hd,hdu,hi,_hi2,ho,hs,h0⟩ := g
  have hu := lt_trans hd hdu
  induction k, hk using Nat.le_induction with
  | base => exact of_decide_eq_true h0
  | succ k hk ih =>
    let z := (result (rest x y k)).1
    have hz : 0 < z := (positive_weights (rest x y k) (by
      intro e he
      simp only [rest,List.mem_append,List.mem_replicate,List.mem_cons,
        List.not_mem_nil,or_false] at he
      rcases he with ⟨_, rfl⟩ | rfl | rfl <;> dsimp <;> constructor <;> omega)).1
    have eq : (result (run x y k)).1 = outer x y * (bulk x y * z) := rfl
    rw [eq] at ih
    rw [(recurrence x y k).2,(recurrence x y k).1,eq,Nat.cast_succ]
    have add : 0 ≤ ((k:ℤ)-27)*(bulk x y - bulk y x)*outer x y*bulk x y*z :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by omega) (by omega)) ha.le) hu.le) hz.le
    change bulk y x * _ + slope x y * z < _
    linarith only [mul_lt_mul_of_pos_left ih hd, mul_le_mul_of_nonneg_right hs hz.le, add]

theorem invasion (y : Fin 256) (h₁ : y.val ≠ 81) (h₂ : y.val ≠ 145)
    (k : ℕ) (hk : 27 ≤ k) (w : ℝ) (h : harmonic (run 81 y.val k) 0 w) :
    1 / ((k:ℝ)+5) < w := by
  have g := cases32 y h₁ h₂
  have hi := bigger _ _ g k hk
  obtain ⟨ha,hd,hdu,hi1,hi2,ho,_,_⟩ := g
  have pos := (positive_weights (run 81 y.val k) (by
    intro e he
    simp only [run,List.mem_cons,List.mem_append,List.mem_replicate,
      List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | ⟨_, rfl⟩ | rfl | rfl <;> dsimp <;> constructor <;> omega)).2
  have hr : (0:ℝ) < ((result (run 81 y.val k)).2 : ℝ) := by exact_mod_cast pos
  have hh : ((result (run 81 y.val k)).2 : ℝ) < ((k:ℝ)+5)*(result (run 81 y.val k)).1 := by
    exact_mod_cast hi
  have rel := telescope _ _ _ h
  simp only [sub_zero,one_mul] at rel
  rw [rel] at hh
  rw [div_lt_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_right _ hr.le
  linarith

-- The two conventions differ only by reversing both port orientations.
-- Distinct total group work and individual selection are possible.
set_option maxHeartbeats 2000000 in
theorem output :
    work 81 81 81 = 20 ∧ work 91 91 91 = 22 ∧
    ∀ y : Fin 256, work y.val y.val y.val ≤ 22 ∧
      (work y.val y.val y.val = 22 ↔ y.val = 91 ∨ y.val = 155) := by
  decide +kernel

set_option maxHeartbeats 5500000 in
theorem reflection : ∀ y : Fin 256,
    work y.val y.val y.val = work (y.val ^^^ 192) (y.val ^^^ 192) (y.val ^^^ 192) ∧
    outer 81 y.val = outer 145 (y.val ^^^ 192) ∧ outer y.val 81 = outer (y.val ^^^ 192) 145 ∧
    bulk 81 y.val = bulk 145 (y.val ^^^ 192) ∧ bulk y.val 81 = bulk (y.val ^^^ 192) 145 ∧
    inner 81 y.val = inner 145 (y.val ^^^ 192) ∧ inner y.val 81 = inner (y.val ^^^ 192) 145 := by
  decide +kernel

theorem mirror_odds (k : ℕ) :
    5*(result (run 81 145 k)).2 = (9*((k:ℤ)+5)-11)*(result (run 81 145 k)).1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have step := recurrence 81 145 k
    have prod : (result (run 81 145 k)).1 = 48*(60*(result (rest 81 145 k)).1) := rfl
    have a : bulk 81 145 = 60 := by decide
    have b : bulk 145 81 = 60 := by decide
    have c : slope 81 145 = 311040 := by decide
    rw [step.1,step.2,a,b,c,Nat.cast_succ]
    linear_combination 60*ih - 540*prod

-- Neutral changes before sending. Then each useful addition moves uphill.
theorem opening : run 64 0 1 = [(72,72),(72,72),(72,72),(72,72),(72,72)] ∧
    run 65 64 1 = [(68,72),(74,76),(74,70),(68,70),(72,76)] ∧
    run 81 65 1 = run 65 64 1 ∧
    (∀ i : Fin 6, bulk (2^i.val) 0 < bulk 0 (2^i.val)) ∧
    (∀ i : Fin 8, bulk (81 ^^^ 2^i.val) 81 < bulk 81 (81 ^^^ 2^i.val)) := by
  decide +kernel

theorem discovery_bound (p : ℝ)
    (h : 999575/1000000 - 32768*(1/10^14)*836113 - 2/32768 ≤ p) :
    9992/10000 < p := by linarith

-- The second rotation takes place in a frame turned through a private
-- angle. A planar unit input x and its relative rotation (c,s)*x.
theorem phase_share (x y c s : ℝ) (h : x^2+y^2 = 1) (j : c^2+s^2 = 1) :
    ((x+(c*x-s*y))/2)^2+((y+(s*x+c*y))/2)^2 = (1+c)/2 ∧
    ((x-(c*x-s*y))/2)^2+((y-(s*x+c*y))/2)^2 = (1-c)/2 := by
  constructor
  · linear_combination ((1+2*c+c^2+s^2)/4)*h + j/4
  · linear_combination ((1-2*c+c^2+s^2)/4)*h + j/4

-- Comparison with the harmonic function for the pessimistic rates.
theorem subharmonic (u d p q up down : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (a : u - 12/25 ≤ up) (b : down ≤ d + 12/25)
    (balance : (25*u-12)*p = (25*d+12)*q) : 0 ≤ up*p-down*q := by
  linarith [mul_le_mul_of_nonneg_right a hp, mul_le_mul_of_nonneg_right b hq]

theorem slope_step (H p q r n : ℝ) (h : H < n) (hr : 0 < r)
    (j : p*q + (1-r)*(1+p-n) ≤ 1) :
    r*H + (1-r)*(1+p) + p*q < n+1 := by
  linarith only [mul_lt_mul_of_pos_left h hr, j]

end KitEcho
