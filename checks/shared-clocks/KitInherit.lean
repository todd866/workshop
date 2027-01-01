import KitLoad
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! A charged local reader and a finite-population comparison.
    The harmonic equation is for one attempted encounter, after common
    positive factors have been cancelled. See KIT_INHERIT.md. -/
namespace KitInherit
open Finset
abbrev Tri := Fin 3
abbrev Kind := Fin 4

-- Input at a level is the public phase. Sample when right must lead.
theorem sample : ∀ x t : Tri, KitLoad.state 3 1 x.val t.val = 0 ↔ t = x := by decide

def tag (p x : Tri) : Tri := ⟨(p.val+x.val)%3,by omega⟩

theorem inherit_phase : ∀ a b c p : Tri, KitLoad.clears a b c = true →
    KitLoad.clears (tag p a) (tag p b) (tag p c) = true := by decide

-- A common translation and permutation leave the count unchanged.
-- Sort readers first and label their guaranteed distinct tags 0,1,2.
def accepted (i : Kind) : ℕ :=
  ((List.finRange 3).flatMap fun a => (List.finRange 3).flatMap fun b =>
    (List.finRange 3).filter fun c => KitLoad.clears
      (if i.val ≥ 1 then 0 else a) (if i.val ≥ 2 then 1 else b)
      (if i.val ≥ 3 then 2 else c)).length

def hits (i : Kind) : ℕ := if i.val ≤ 1 then 2 else if i.val = 2 then 3 else 9
theorem counted : ∀ i : Kind, accepted i = 3 * hits i := by decide

-- A valid transmitted triple has sum zero. Rotating each coordinate
-- by an offset therefore preserves the sum class of the offsets.
theorem zero_sum : ∀ a b c : Tri, KitLoad.clears a b c = true →
    (a.val+b.val+c.val)%3 = 0 := by decide

theorem shifted_sum (a b c x y z : Tri) (h : KitLoad.clears a b c = true) :
    ((tag a x).val+(tag b y).val+(tag c z).val)%3 = (x.val+y.val+z.val)%3 := by
  have := zero_sum a b c h
  unfold tag
  simp only
  omega

-- With independent uniform pairs of shifts constrained to sum to zero,
-- only the all-reader output can retain the sum constraint.
def weight (noisy : Bool) (i : Kind) : ℚ :=
  if noisy then (if i.val = 3 then 6 else 2) else hits i
def share (i : Kind) : ℚ := 10*i.val/(36-2*(i.val : ℚ))
def score (noisy : Bool) (i : Kind) : ℚ :=
  if noisy then
    (if i.val = 0 then 50 else if i.val = 1 then 46 else if i.val = 2 then 40 else 17 : ℚ)/50
  else (if i.val = 0 then 25 else if i.val = 1 then 22 else if i.val = 2 then 16 else 6 : ℚ)/25

def mean (i : Kind) (v : Kind → ℚ) : ℚ :=
  let p := share i
  (1-p)^3 * v 0 + 3*p*(1-p)^2 * v 1 + 3*p^2*(1-p) * v 2 + p^3 * v 3

def gain (noisy : Bool) (i j : Kind) : ℚ :=
  weight noisy i * (1 - mean i (score noisy) / score noisy j)
def pure (i j : Kind) : Prop := (i = 0 ∧ j = 0) ∨ (i = 3 ∧ j = 3)
instance (i j : Kind) : Decidable (pure i j) := by unfold pure; infer_instance

theorem costs : ∀ i : Kind, 0 < i.val → i.val < 3 → 3 * share i < i.val := by
  intro i
  fin_cases i <;> norm_num [share]
theorem signs (noisy : Bool) : ∀ i : Kind, 0 < score noisy i ∧ 0 < weight noisy i ∧ 0 ≤ share i ∧ share i ≤ 1 := by
  intro i
  cases noisy <;> fin_cases i <;> norm_num [share, score, weight, hits]

set_option maxHeartbeats 2000000 in
theorem certificate (noisy : Bool) : ∀ i j : Kind,
    0 ≤ gain noisy i j + gain noisy j i ∧ (¬pure i j → 0 < gain noisy i j + gain noisy j i) := by
  intro i j
  cases noisy <;> fin_cases i <;> fin_cases j <;> norm_num [gain, score, weight, hits, mean, share, pure]

variable {n : ℕ}
abbrev Pop (n : ℕ) := Fin n → Kind
abbrev Pair (n : ℕ) := Fin n × Fin n

def V (noisy : Bool) (s : Pop n) : ℚ := ∏ b, score noisy (s b)
def change (noisy : Bool) (f : Pop n → ℚ) (s : Pop n) (a b : Fin n) :=
  weight noisy (s a) * (mean (s a) (fun j => f (Function.update s b j)) - f s)
def both (noisy : Bool) (f : Pop n → ℚ) (s : Pop n) (e : Pair n) :=
  change noisy f s e.1 e.2 + change noisy f s e.2 e.1

theorem Vpos (noisy : Bool) (s : Pop n) : 0 < V noisy s := prod_pos fun b _ => (signs noisy (s b)).1

theorem replaced (noisy : Bool) (s : Pop n) (b : Fin n) (j : Kind) :
    V noisy (Function.update s b j) = V noisy s / score noisy (s b) * score noisy j := by
  have nz := (signs noisy (s b)).1.ne'
  unfold V
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ b),
      ← Finset.prod_erase_mul _ (fun t => score noisy (s t)) (Finset.mem_univ b),
      mul_div_cancel_right₀ _ nz, Function.update_self]
  apply congrArg (· * score noisy j)
  exact Finset.prod_congr rfl (fun a ha => by
    rw [Function.update_of_ne (Finset.mem_erase.mp ha).1])

theorem account (noisy : Bool) (s : Pop n) (a b : Fin n) :
    change noisy (V noisy) s a b = -V noisy s * gain noisy (s a) (s b) := by
  simp only [change, mean, replaced, gain]
  ring

theorem pair_test (noisy : Bool) (s : Pop n) (e : Pair n) :
    both noisy (V noisy) s e ≤ 0 ∧ (¬pure (s e.1) (s e.2) → both noisy (V noisy) s e < 0) := by
  rw [both, account, account, ← mul_add]
  have h := certificate noisy (s e.1) (s e.2)
  exact ⟨mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Vpos noisy s).le) h.1,
    fun bad => mul_neg_of_neg_of_pos (neg_neg_of_pos (Vpos noisy s)) (h.2 bad)⟩

-- At a minimum of F+V no attempted directed change can lower its mean.
theorem local_min (noisy : Bool) (F : Pop n → ℚ) (s : Pop n)
    (low : ∀ y, F s + V noisy s ≤ F y + V noisy y) (a b : Fin n) :
    0 ≤ change noisy F s a b + change noisy (V noisy) s a b := by
  let p := share (s a)
  let d : Kind → ℚ := fun j => F (Function.update s b j) + V noisy (Function.update s b j)
    - (F s + V noisy s)
  have hd (j : Kind) : 0 ≤ d j := sub_nonneg.mpr (low _)
  have hp : 0 ≤ p := (signs noisy (s a)).2.2.1
  have hq : 0 ≤ 1-p := sub_nonneg.mpr (signs noisy (s a)).2.2.2
  rw [change, change, ← mul_add]
  apply mul_nonneg (signs noisy (s a)).2.1.le
  have eq : mean (s a) (fun j => F (Function.update s b j)) - F s +
      (mean (s a) (fun j => V noisy (Function.update s b j)) - V noisy s) =
      (1-p)^3*d 0 + 3*p*(1-p)^2*d 1 + 3*p^2*(1-p)*d 2 + p^3*d 3 := by
    unfold d p mean
    ring
  rw [eq]
  exact add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (pow_nonneg hq _) (hd 0))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp) (pow_nonneg hq _)) (hd 1)))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hp _)) hq) (hd 2)))
    (mul_nonneg (pow_nonneg hp _) (hd 3))

-- A meeting is on an unordered pair. Its chance may depend on the
-- entire configuration. At least one non-pure encounter must be possible
-- in each nonterminal configuration.
def purePop (s : Pop n) : Prop := s = (fun _ => 0) ∨ s = (fun _ => 3)

structure Contest (noisy : Bool) (n : ℕ) where
  meet : Pop n → Pair n → ℚ
  nonneg : ∀ s e, 0 ≤ meet s e
  exposed : ∀ s, ¬purePop s → ∃ e, 0 < meet s e ∧ ¬pure (s e.1) (s e.2)
  F : Pop n → ℚ
  noReader : F (fun _ => 0) = 0
  allReader : F (fun _ => 3) = 1
  harmonic : ∀ s, ∑ e, meet s e * both noisy F s e = 0

theorem fixation (noisy : Bool) (c : Contest noisy n) (x : Pop n) : 1 ≤ c.F x + V noisy x := by
  obtain ⟨s,_,hs⟩ := Finset.exists_min_image Finset.univ (fun y => c.F y + V noisy y)
    ⟨x, mem_univ _⟩
  have low (y : Pop n) : c.F s + V noisy s ≤ c.F y + V noisy y := hs y (mem_univ y)
  apply le_trans _ (low x)
  by_cases h : purePop s
  · rcases h with h|h
    · rw [h,c.noReader]
      have e : score noisy 0 = 1 := by cases noisy <;> norm_num [score]
      simp [V,e]
    · rw [h,c.allReader]
      exact le_add_of_nonneg_right (Vpos noisy _).le
  have lower (e : Pair n) : 0 ≤ both noisy c.F s e + both noisy (V noisy) s e := by
    unfold both
    linarith [local_min noisy c.F s low e.1 e.2, local_min noisy c.F s low e.2 e.1]
  have strictly : 0 < ∑ e, c.meet s e * both noisy c.F s e := by
    apply Finset.sum_pos'
    · intro e _
      exact mul_nonneg (c.nonneg s e) (by linarith [lower e,(pair_test noisy s e).1])
    · obtain ⟨e,w,hh⟩ := c.exposed s h
      exact ⟨e,mem_univ _,mul_pos w (by linarith [lower e,(pair_test noisy s e).2 hh])⟩
  rw [c.harmonic] at strictly
  exact (lt_irrefl _ strictly).elim

def founder (b : Fin n) : Pop n := Function.update (fun _ => 0) b 1

theorem founder_bound (noisy : Bool) (c : Contest noisy n) (b : Fin n) :
    (if noisy then (2:ℚ) / 25 else 3/25) ≤ c.F (founder b) := by
  have hz : score noisy 0 = 1 := by cases noisy <;> norm_num [score]
  have val : V noisy (founder b) = score noisy 1 := by
    rw [founder,replaced,hz]
    simp [V,hz]
  have h := fixation noisy c (founder b)
  rw [val] at h
  cases noisy <;> norm_num [score] at h ⊢ <;> linarith

theorem above_neutral (noisy : Bool) (c : Contest noisy n) (b : Fin n)
    (hn : (if noisy then 5 else 3) ≤ n) :
    1 / (3 * (n : ℚ)) < c.F (founder b) := by
  apply lt_of_lt_of_le _ (founder_bound noisy c b)
  cases noisy
  · have h : (3 : ℚ) ≤ n := by exact_mod_cast (show 3 ≤ n from hn)
    change 1 / (3 * (n : ℚ)) < 3/25
    rw [div_lt_iff₀ (by linarith : 0 < 3 * (n : ℚ))]
    linarith
  · have h : (5 : ℚ) ≤ n := by exact_mod_cast (show 5 ≤ n from hn)
    change 1 / (3 * (n : ℚ)) < 2/25
    rw [div_lt_iff₀ (by linarith : 0 < 3 * (n : ℚ))]
    linarith

theorem initial_loss : 3 * share 1 - 1 = -2/17 := by norm_num [share]

end KitInherit
