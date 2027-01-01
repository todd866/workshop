import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local obstructions and work balances for KIT_FRONT.md.
The concurrency argument and torus dynamics are written separately. -/
namespace KitFront

def barrier (a b : Fin 3) (i : Fin 2) (j : Fin 5) (n : ℕ) : Bool :=
  let l := (i.val + n) % 2 == 1
  let r := decide (2 ≤ (j.val + 25 - 2*n) % 5)
  (a != b) && (((n%3 == a.val) && l && !r) || ((n%3 == b.val) && !l && r))

def first (i : Fin 2) (j : Fin 5) (a b : Fin 3) : ℕ :=
  ((List.range 11).find? (barrier a b i j)).getD 11

def trials (i : Fin 2) (j : Fin 5) :=
  [first i j 0 1, first i j 0 2, first i j 1 0,
   first i j 1 2, first i j 2 0, first i j 2 1]

theorem durations : trials 1 2 = [6,5,9,5,8,7] := by decide

set_option maxHeartbeats 5000000 in
theorem test_exact : ∀ (i : Fin 2) (j : Fin 5) (a b : Fin 3),
    first i j a b = 11 ↔ a = b := by decide

theorem same_never_blocks (a : Fin 3) (i : Fin 2) (j : Fin 5) (n : ℕ) :
    barrier a a i j n = false := by simp [barrier]

def funds (i : Fin 2) (j : Fin 5) (c : ℕ) : Prop :=
  ∀ a b : Fin 3, a ≠ b → c ≤ 2 * first i j a b

instance (i : Fin 2) (j : Fin 5) (c : ℕ) : Decidable (funds i j c) := by
  unfold funds
  infer_instance

set_option maxHeartbeats 5000000 in
theorem unique_start : ∀ (i : Fin 2) (j : Fin 5),
    funds i j 10 ↔ i = 1 ∧ j = 2 := by decide

set_option maxHeartbeats 5000000 in
theorem no_eleven : ∀ (i : Fin 2) (j : Fin 5), ¬ funds i j 11 := by decide

theorem two_retries : ∀ a b : Fin 3, b = a ∨ b + 1 = a ∨ b + 1 + 1 = a := by decide

theorem retry_paid (a b : Fin 3) (h : a ≠ b) (c : ℕ) (hc : c ≤ 10) :
    c ≤ 2 * first 1 2 a b :=
  hc.trans (((unique_start 1 2).mpr ⟨rfl,rfl⟩) a b h)

theorem two_children (c : ℕ) (hc : c ≤ 10) : 2*c + 2 ≤ 11 + 11 := by omega

theorem mutual_veto (a b c d : ℕ) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (da : d ≤ a) :
    a = b ∧ b = c ∧ c = d := by omega

-- Left and right charges after the two possible orders of service.
theorem left_return (x q : ℝ) (h : q ≤ x) (hx : x < 1) (hq : 0 < q) :
    0 ≤ x-q ∧ x-q < 1 ∧ 1-x+1-(1-q) = 1-(x-q) := by
  constructor
  · linarith
  constructor
  · linarith
  · ring

theorem right_return (x q : ℝ) (h : x < q) (hx : 0 ≤ x) (hq : q < 1) :
    0 ≤ x+1-q ∧ x+1-q < 1 ∧ 1-x-(1-q) = 1-(x+1-q) := by
  constructor
  · linarith
  constructor
  · linarith
  · ring

theorem no_floor_cross (x y k e : ℝ) (hl : k+e ≤ x) (hh : x ≤ k+1-e)
    (lo : -e < y-x) (hi : y-x < e) : k < y ∧ y < k+1 := by
  constructor <;> linarith

theorem jitter (n dx dq e f g : ℝ) (hn : 0 ≤ n) (hc : n ≤ 11)
    (hx : -e ≤ dx) (hy : dx ≤ e) (hq : -f ≤ dq) (hr : dq ≤ f)
    (budget : e + 11*f < g) : -g < dx-n*dq ∧ dx-n*dq < g := by
  have hf : 0 ≤ f := by linarith
  have cap := mul_le_mul_of_nonneg_right hc hf
  have lo := mul_le_mul_of_nonneg_left hq hn
  have hi := mul_le_mul_of_nonneg_left hr hn
  constructor <;> linarith

end KitFront
