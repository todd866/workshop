import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact payments and limits of the finite-depth recursion. Physical
installation, independence and the probability interpretation are inputs. -/
namespace KitDescent
open Filter Topology

def lead (inc k : ℕ) : Bool := (143 + k * inc) % 154 + inc >= 154

def available (inc n : ℕ) : Bool := lead inc (3*n) || lead inc (3*n+1)

-- Signed balance in fifths, minimum, maximum, then two private totals.
-- Offset k starts a new account without altering either rotation.
def book (a b k : ℕ) : ℕ → ℤ × ℤ × ℤ × ℕ × ℕ
  | 0 => (12,12,12,0,0)
  | n+1 =>
    let (x,lo,hi,u,v) := book a b k n
    let j := k+n
    let y := x + (if available a j || available b j then 2 else -3)
    (y, min lo y, max hi y, u+(lead a (3*j+2)).toNat, v+(lead b (3*j+2)).toNat)

set_option maxRecDepth 7000
set_option maxHeartbeats 4000000

theorem first : book 44 42 0 120 = (142,12,142,34,33) ∧
    book 44 42 0 121 = (144,12,144,34,33) := by decide

theorem second : book 44 42 121 128 = (143,12,143,36,35) ∧
    book 44 42 121 129 = (145,12,145,37,35) := by decide

theorem failure : (book 44 44 0 90).2.1 ≥ 0 ∧ (book 44 44 0 91).1 = -1 ∧
    (book 44 44 0 91).2.2.1 = 20 ∧ (book 42 42 0 49).2.1 ≥ 0 ∧
    (book 42 42 0 50).1 = -3 ∧ (book 42 42 0 50).2.2.1 = 18 := by decide

-- Two different child slots, independently viable with probabilities p,q.
noncomputable def advance (p q x : ℝ) := (p+q)*x - p*q*x^2
noncomputable def survives (p q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => advance p q (survives p q n)

theorem union (p q x : ℝ) :
    advance p q x = 1 - (1-p*x)*(1-q*x) := by unfold advance; ring

theorem limit (p q t : ℝ) (p0 : 0 < p) (q0 : 0 < q) (p1 : p ≤ 1) (q1 : q ≤ 1)
    (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (f : p+q = 1+p*q*t ∨ (p+q ≤ 1 ∧ t = 0)) :
    Tendsto (survives p q) atTop (𝓝 t) := by
  have fixed : advance p q t = t := by
    unfold advance
    rcases f with h | ⟨_,h⟩
    · rw [h]; ring
    · rw [h]; ring
  have mono : ∀ x y : ℝ, x ≤ y → y ≤ 1 → advance p q x ≤ advance p q y := by
    intro x y h hy
    have a : 0 ≤ p*(1-q) + q*(1-p) :=
      add_nonneg (mul_nonneg p0.le (by linarith)) (mul_nonneg q0.le (by linarith))
    have b : 0 ≤ p+q - p*q*(y+x) := by
      linarith [mul_nonneg (mul_pos p0 q0).le (show 0 ≤ 2-(y+x) by linarith)]
    unfold advance
    linarith [mul_nonneg (sub_nonneg.mpr h) b]
  have one : advance p q 1 ≤ 1 := by
    rw [union]
    nlinarith [mul_nonneg (sub_nonneg.mpr p1) (sub_nonneg.mpr q1)]
  have bounds : ∀ n, t ≤ survives p q n ∧ survives p q n ≤ 1 := by
    intro n
    induction n with
    | zero => exact ⟨t1,le_rfl⟩
    | succ n ih =>
      rw [survives]
      exact ⟨fixed ▸ mono t _ ih.1 ih.2, (mono _ _ ih.2 le_rfl).trans one⟩
  have anti : Antitone (survives p q) := by
    apply antitone_nat_of_succ_le
    intro n
    induction n with
    | zero => exact one
    | succ n ih => exact mono _ _ ih (bounds n).2
  let L := ⨅ n, survives p q n
  have low : t ≤ L := le_ciInf (fun i => (bounds i).1)
  have hlim : Tendsto (survives p q) atTop (𝓝 L) :=
    tendsto_atTop_ciInf anti ⟨t, by rintro _ ⟨n,rfl⟩; exact (bounds n).1⟩
  have shift := (tendsto_add_atTop_iff_nat 1).mpr hlim
  have next : Tendsto (fun n => survives p q (n+1)) atTop (𝓝 (advance p q L)) := by
    simp only [survives, advance]
    exact (tendsto_const_nhds.mul hlim).sub (tendsto_const_nhds.mul (hlim.pow 2))
  have eq : L = advance p q L := tendsto_nhds_unique shift next
  have final : L = t := by
    by_contra ne
    have lt := lt_of_le_of_ne low (Ne.symm ne)
    have gap : p+q-1 < p*q*L := by
      rcases f with h | ⟨h,_⟩
      · linarith [mul_lt_mul_of_pos_left lt (mul_pos p0 q0)]
      · linarith [mul_pos (mul_pos p0 q0) (t0.trans_lt lt)]
    unfold advance at eq
    linarith [mul_lt_mul_of_pos_right gap (t0.trans_lt lt)]
  rwa [← final]

theorem distinct :
    Tendsto (survives (2*34*33/(67*66)) (2*37*35/(72*71))) atTop
      (𝓝 (2417/44030)) := by
  apply limit <;> norm_num

theorem independent :
    Tendsto (survives (2*34*33/67^2) (2*37*35/72^2)) atTop (𝓝 0) := by
  apply limit <;> norm_num

theorem loss_boundary (loss : ℝ) :
    1 < (1-loss)*(34/67 + 1295/2556) ↔ loss < 2417/173669 := by
  constructor <;> intro h <;> linarith

-- Holding the private type marginal fixed, crossing the branching
-- threshold requires negative covariance between the two positions.
theorem covariance (p joint offdiag : ℝ) (h : offdiag = 2*(p-joint)) :
    offdiag = 1/2 - 2*(p-1/2)^2 - 2*(joint-p^2) := by
  rw [h]; ring

theorem critical_pair (p q j k : ℝ) :
    1 < 2*(p-j) + 2*(q-k) ↔
      (j-p^2)+(k-q^2) < -((p-1/2)^2+(q-1/2)^2) := by
  constructor <;> intro h <;> linarith

-- Append simultaneous claims in physical slot order. Rotate the entire
-- local receipt word by a specified number of claims, ignoring empty cycles.
def receipts (a b k n : ℕ) : List Bool :=
  (List.range n).flatMap fun i =>
    let j := 3*(k+i)+2
    (if lead a j then [false] else []) ++ (if lead b j then [true] else [])

def tally (w : List Bool) (offset : ℕ) : ℕ :=
  ((w.zip (w.drop offset ++ w.take offset)).filter fun pair => pair.1 != pair.2).length

def testWord (a b k n : ℕ) :=
  let w := receipts a b k n
  (w.length, tally w 1, tally w 4)

theorem early_order :
    testWord 44 42 0 121 = (67,44,24) ∧ testWord 42 44 0 121 = (67,42,24) := by decide

theorem late_order :
    testWord 44 42 121 129 = (72,46,28) ∧ testWord 42 44 121 129 = (72,46,28) := by decide

-- A freshly mixed child has each orientation with equal probability.
-- For these two offsets the second-window hit probability is unchanged.
theorem mixture (a b q x : ℝ) :
    (advance a q x + advance b q x)/2 = advance ((a+b)/2) q x := by
  unfold advance
  ring

theorem adjacent :
    Tendsto (survives ((44/67 + 42/67)/2) (46/72)) atTop (𝓝 (677/989)) := by
  apply limit <;> norm_num

theorem fourth :
    Tendsto (survives (24/67) (28/72)) atTop (𝓝 0) := by
  apply limit <;> norm_num

end KitDescent
