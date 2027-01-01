import Mathlib.Data.Fin.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! KIT_TRIT.md. Only the pulse register is reversible. The finite control
problem supplies gain, cost and secondary outcome intervals separately. -/
namespace KitTrit

abbrev Key := Fin 3

-- Use the aligned carrier as a phase reference. The old register leaves.
def load (phase : Key) (old packet : Key) : Key × Key := (packet - phase, old)
def unload (phase : Key) (result : Key × Key) : Key × Key :=
  (result.2, result.1 + phase)

theorem reversible_load : ∀ p x q, unload p (load p x q) = (x,q) := by decide
theorem aligned_load : ∀ p x, load p x p = (0,x) := by decide

def left (x : Key) : Key := if x = 0 then 0 else if x = 1 then 2 else 1
def right (x : Key) : Key := if x = 2 then 2 else if x = 0 then 1 else 0

theorem reversible_letters : ∀ x, left (left x) = x ∧ right (right x) = x := by decide
theorem order_visible : right (left 0) = 1 ∧ left (right 0) = 2 := by decide

theorem reversible_bit (f : Bool → Bool) (h : Function.Injective f) :
    f = id ∨ f = Bool.not := by
  have neq : f false ≠ f true := h.ne (by decide)
  cases a : f false <;> cases b : f true <;> simp [a,b] at neq
  · left; funext x; cases x <;> simp [a,b]
  · right; funext x; cases x <;> simp [a,b]

theorem bit_swap (f g : Bool → Bool) (hf : Function.Injective f)
    (hg : Function.Injective g) (x : Bool) : f (g x) = g (f x) := by
  rcases reversible_bit f hf with e|e <;> rcases reversible_bit g hg with h|h <;> rw [e,h] <;> rfl

-- A uniform, independent initial key leaves a uniform key after every
-- fixed word of bijections, including a word chosen by an independent path.
theorem one_preimage {A : Type*} (f : A → A) (h : Function.Bijective f) (y : A) :
    ∃! x, f x = y := by
  obtain ⟨x, hx⟩ := h.2 y
  exact ⟨x, hx, fun z hz => h.1 (hz.trans hx.symm)⟩

-- Resolvent residual. Both the post-value sup norm and the pre-mass sum
-- norm obey this scalar inequality at continuation probability 63/64.
theorem residual_bound (err residual : ℝ)
    (h : err ≤ residual + 63/64 * err) : err ≤ 64 * residual := by linarith

theorem paid_by_share (amount c : ℝ) (paid : 1 ≤ amount) (price : c ≤ 1/3) :
    0 ≤ amount/3-c := by linarith

-- x, y, z indicate carriers. With probability r a common ancestor draws
-- one Bernoulli p for all three. Otherwise the draws are independent.
def average (p r : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  r*((1-p)*f 0 0 0 + p*f 1 1 1) + (1-r)*(
    (1-p)^3*f 0 0 0 + p^3*f 1 1 1 +
    p*(1-p)^2*(f 1 0 0 + f 0 1 0 + f 0 0 1) +
    p^2*(1-p)*(f 1 1 0 + f 1 0 1 + f 0 1 1))

def team (b a d e x y z : ℝ) : ℝ := b+a*x+d*y+e*z
noncomputable def individual (total fee bit : ℝ) : ℝ := total/3 - fee*bit
noncomputable def share (x y z : ℝ) : ℝ := (x+y+z)/3

theorem mean_total (p r b a d e f g h : ℝ) :
    average p r (fun x y z => team b a d e x y z - (f*x+g*y+h*z)) =
      b + p*((a+d+e)-(f+g+h)) := by
  unfold average team
  ring

theorem between_groups (p r b a d e f g h : ℝ) :
    average p r (fun x y z => (share x y z-p) *
      ((team b a d e x y z - (f*x+g*y+h*z))/3)) =
      p*(1-p)*(1+2*r)*((a+d+e)-(f+g+h))/9 := by
  unfold average team share
  ring

theorem within_groups (p r b a d e f g h : ℝ) :
    average p r (fun x y z =>
      let total := team b a d e x y z
      let m := share x y z
      ((x-m)*individual total f x + (y-m)*individual total g y +
       (z-m)*individual total h z)/3) = -2*p*(1-p)*(1-r)*(f+g+h)/9 := by
  unfold average team individual share
  ring

noncomputable def margin (r gain fee : ℝ) : ℝ := (1+2*r)*gain/3-fee

theorem direct_pooling (p r b a d e f g h : ℝ) :
    average p r (fun x y z =>
      let total := team b a d e x y z
      x*individual total f x + y*individual total g y + z*individual total h z)
    - p * (b+p*((a+d+e)-(f+g+h))) =
      p*(1-p)*margin r (a+d+e) (f+g+h) := by
  unfold average team individual margin
  ring

theorem price_sum (p r gain fee : ℝ) :
    p*(1-p)*(1+2*r)*(gain-fee)/9 - 2*p*(1-p)*(1-r)*fee/9 =
    p*(1-p)*margin r gain fee/3 := by
  unfold margin
  ring

theorem selection (p p' r gain fee total : ℝ) (positive : 0 < total)
    (hp : 0 < p) (rare : p < 1)
    (price : total/3*(p'-p) = p*(1-p)*margin r gain fee/3) :
    p < p' ↔ 3*fee < (1+2*r)*gain := by
  have h : 0 < p*(1-p) := mul_pos hp (by linarith)
  have d : 0 < total/3 := by linarith
  rw [← sub_pos, ← mul_pos_iff_of_pos_left d, price,
    div_pos_iff_of_pos_right (by norm_num : (0:ℝ) < 3), mul_pos_iff_of_pos_left h]
  unfold margin
  constructor <;> intro <;> linarith

theorem negative_within (p r fee : ℝ) (h : 0 < p) (u : p < 1) (s : r < 1)
    (c : 0 < fee) : -2*p*(1-p)*(1-r)*fee/9 < 0 := by
  have t : 0 < p*(1-p)*(1-r)*fee := mul_pos (mul_pos (mul_pos h (by linarith))
    (by linarith)) c
  linarith

-- Micro-unit gain per installation. These bounded inputs come from the checker.
theorem deployment (x y z : ℝ)
    (hx : 2.22474 < x ∧ x < 2.22475)
    (hy : 1.99780 < y ∧ y < 1.99781)
    (hz : 1.97359 < z ∧ z < 1.97360) :
    margin 0 x 1.9 < 0 ∧ margin 0.9 x 1.9 > 0 ∧
    margin 0.9 y 1.9 < 0 ∧ margin 0.94 y 1.9 > 0 ∧
    margin 0.94 z 1.9 < 0 ∧ margin 0.99 z 1.9 > 0 ∧ z < y ∧ y < x := by
  unfold margin
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

-- Changes in tree probability in billionths. No such term enters fitness.
theorem clock_reversal (x y z : ℝ)
    (hx : -3.8385 < x ∧ x < -3.8375)
    (hy : 9.3215 < y ∧ y < 9.3225)
    (hz : -4.4485 < z ∧ z < -4.4475) :
    x < 0 ∧ 0 < x+y+z ∧ x+y+z < x+y := by
  exact ⟨by linarith, by linarith, by linarith⟩

-- The marginal values of table entries add because exactly one key acts.
theorem edit_bound {A : Type*} (u s : Finset A) (d : A → ℝ) (τ : ℝ)
    (hs : s ⊆ u) (hn : s.card ≤ 7) (ht : 0 ≤ τ) :
    ∑ x ∈ s, d x ≤ 7*τ + ∑ x ∈ u, max 0 (d x - τ) := by
  have size : (s.card : ℝ) ≤ 7 := by exact_mod_cast hn
  calc
    _ ≤ ∑ x ∈ s, (τ + max 0 (d x-τ)) :=
      Finset.sum_le_sum fun x _ => by linarith [le_max_right (0:ℝ) (d x-τ)]
    _ = (s.card : ℝ)*τ + ∑ x ∈ s, max 0 (d x-τ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right size ht)
      (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => le_max_left _ _)

theorem eight_entries (n g7 g8 : ℝ) (hn : 0.51696 < n ∧ n < 0.51697)
    (h7 : g7 < 1.04628) (h8 : 1.06729 < g8) :
    margin 0.9 g7 (1.9*n) < 0 ∧ 0 < margin 0.9 g8 (1.9*n) := by
  unfold margin
  constructor <;> linarith

end KitTrit
