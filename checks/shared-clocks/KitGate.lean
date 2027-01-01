import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A path test for heritable gates. A branch is charged a mark for a
copying gate whose two input signs agree. The finite table hypotheses
are checked separately by kit_gate.py. Sibling types need not be independent. -/

namespace KitGate

-- A fair fresh pair stays fair after any reversible gate.
theorem fair_port (f : (Bool × Bool) ≃ (Bool × Bool)) :
    (∑ p : Bool × Bool, if (f p).1 then 1 else 0 : ℕ) = 2 := by
  rw [Equiv.sum_comp f (fun p : Bool × Bool => if p.1 then 1 else (0 : ℕ))]
  decide

-- Relative coordinates. Save the displaced sign in the second output.
def swapGate (reference fresh cell : Bool) : Bool × Bool :=
  (reference ^^ cell, reference ^^ fresh)

theorem undo (a b c : Bool) :
    swapGate a (swapGate a b c).1 (swapGate a b c).2 = (b,c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem prepared (a b : Bool) : (swapGate a b false).1 = a := by
  cases a <;> rfl

-- With 34 quarter-units, a seventh cheap claim is feasible precisely
-- when all six earlier claims paid the lower quote.
theorem last_place (n : ℕ) (hn : n ≤ 6) :
    (306 * (6-n) + 307*n + 306 ≤ 34*63 ↔ n = 0) ∧
    34*63 < 306 * (6-n) + 307*n + 307 := by omega

theorem mixed_advantage :
    (3 + (1:ℚ)/2^6)/8 - 3/8 = 1/512 ∧
    (3 + (1:ℚ)/2^6)/16 - 3/16 = 1/1024 := by norm_num

-- The compact 32-row arithmetic, in the same order as WEIGHT in
-- kit_gate.py. Arithmetic here uses natural numbers with denominators
-- cleared. No spectral computation is needed.
abbrev Tag := Fin 8
abbrev Col := Fin 4 → ℕ

def scores : Tag → Col := ![
    ![1000000,951255,473172,477577], ![996379,945488,471510,468533],
    ![310305,293603,146801,143543], ![310930,295407,147310,146380],
    ![458456,435258,217055,215686], ![458456,435258,217055,215686],
    ![680241,644423,321368,321079], ![680241,644423,321368,321079]]

def mix (s : Tag) (b : ℕ) : Col := fun i =>
  4975 * scores ⟨2*(s.val/2)+b%2, by omega⟩ i +
  4 * scores ⟨b%2, by omega⟩ i + 4 * scores ⟨2+b%2, by omega⟩ i +
  16 * scores ⟨4+b%2, by omega⟩ i + scores ⟨6+b%2, by omega⟩ i

def agree (v : Col) : Col := ![
  84*v 0 + 117*v 1 + 105*v 2 + 93*v 3,
  174*v 0 + 51*v 1 + 54*v 2 + 57*v 3,
  87*v 0 + 24*v 1 + 27*v 2 + 30*v 3,
  84*v 0 + 30*v 1 + 27*v 2 + 27*v 3]

def oppose (v : Col) : Col := ![
  81*v 0 + 117*v 1 + 105*v 2 + 93*v 3,
  168*v 0 + 54*v 1 + 54*v 2 + 54*v 3,
  84*v 0 + 27*v 1 + 27*v 2 + 27*v 3,
  81*v 0 + 27*v 1 + 27*v 2 + 27*v 3]

def rowNum (s : Tag) (i : Fin 4) : ℕ :=
  let extra := if s.val ≥ 6 then 158488 else 1
  let a := 64 * agree (mix s 0) i + if i = 0 then 3 * extra * scores 6 0 else 0
  let d := 64 * oppose (mix s 1) i + if i = 3 then 3 * extra * scores 7 0 else 0
  if s = 0 then 2*a else if s = 2 then 2*d else a+d

theorem certificate : ∀ (s : Tag) (i : Fin 4), 1 ≤ scores s i ∧
    (if s = 0 then 199 else 200) * rowNum s i * 100000 ≤
      200 * 184320000 * 99748 * scores s i := by decide

theorem kept_rows :
    let u : Col := ![10000,9513,4732,4776]
    ∀ i : Fin 4, 10005 * 288 * 5000 * u i ≤ 10000 * 4979 * agree u i := by decide

variable {ι Ω : Type}

structure Law (I O : Type) where
  children : I → O → List I
  avg : (O → ℝ) → ℝ
  mono : ∀ {f g}, (∀ k, f k ≤ g k) → avg f ≤ avg g
  constant : ∀ a, avg (fun _ => a) = a
  scale : ∀ a f, avg (fun k => a * f k) = a * avg f

def mass (w : ι → ℝ) : List ι → ℝ
  | [] => 0
  | i :: xs => w i + mass w xs

def mean (B : Law ι Ω) (w : ι → ℝ) (i : ι) : ℝ :=
  B.avg fun k => mass w (B.children i k)

theorem mass_dom (p w : ι → ℝ) (a b : ℝ)
    (h : ∀ i, a * p i ≤ b * w i) (xs : List ι) : a * mass p xs ≤ b * mass w xs := by
  induction xs with
  | nil => simp [mass]
  | cons i xs ih => simp only [mass, mul_add]; exact add_le_add (h i) ih

-- Expected number of paths with at most k marked parents among their
-- first n offers. The last node is a funded offer, yet to have its trial.
noncomputable def few (B : Law ι Ω) (mark : ι → ℕ) : ℕ → ℕ → ι → ℝ
  | 0, _ => fun _ => 1
  | n+1, k => fun i =>
      if mark i ≤ k then mean B (few B mark n (k - mark i)) i else 0

theorem tilted (B : Law ι Ω) (mark : ι → ℕ) (w : ι → ℝ)
    (hw : ∀ i, 1 ≤ w i) (z r : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) (hr : 0 ≤ r)
    (row : ∀ i, z ^ mark i * mean B w i ≤ r * w i) (n k : ℕ) (i : ι) :
    z ^ k * few B mark n k i ≤ r ^ n * w i := by
  induction n generalizing k i with
  | zero =>
    simpa only [few, mul_one, pow_zero, one_mul] using
      (pow_le_one₀ hz.1 hz.2 (n := k)).trans (hw i)
  | succ n ih =>
    simp only [few]
    split
    next h =>
      have hh := B.mono (fun s => mass_dom (few B mark n (k - mark i)) w
        (z ^ (k - mark i)) (r ^ n) (ih (k - mark i)) (B.children i s))
      rw [B.scale, B.scale] at hh
      have henn := mul_le_mul_of_nonneg_left hh (pow_nonneg hz.1 (mark i))
      have hrow := mul_le_mul_of_nonneg_left (row i) (pow_nonneg hr n)
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h] at henn
      unfold mean at hrow ⊢
      rw [pow_succ]
      exact henn.trans (by convert hrow using 1 <;> ring)
    next =>
      rw [mul_zero]
      exact mul_nonneg (pow_nonneg hr _) (le_trans zero_le_one (hw i))

theorem pair_rate : (99748/100000 : ℝ)^2 < 199/200 ∧
    (99748/100000 : ℝ)^2 / (199/200) < 99997/100000 := by norm_num

theorem even_bound (B : Law ι Ω) (mark : ι → ℕ) (w : ι → ℝ)
    (hw : ∀ i, 1 ≤ w i)
    (row : ∀ i, (199/200:ℝ) ^ mark i * mean B w i ≤ 99748/100000 * w i)
    (n : ℕ) (i : ι) :
    few B mark (2*n) n i ≤ (99997/100000:ℝ)^n * w i := by
  have h := tilted B mark w hw (199/200) (99748/100000)
    ⟨by norm_num, by norm_num⟩ (by norm_num) row (2*n) n i
  rw [pow_mul] at h
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) pair_rate.2.le n) (zero_le_one.trans (hw i)))
  rw [div_pow, div_mul_eq_mul_div]
  exact (le_div_iff₀' (by positivity)).mpr h

def stamp (s : Tag) : ℕ := if s = 0 then 1 else 0

-- Concrete tail bound conditional only on the enumerated weighted means.
-- States sharing a tag can still have different offspring laws.
theorem majority_tail (B : Law ι Ω) (kind : ι → Tag) (slot : ι → Fin 4)
    (rows : ∀ i, mean B (fun j => (scores (kind j) (slot j) : ℝ)) i =
        (rowNum (kind i) (slot i) : ℝ) / 184320000) (n : ℕ) (i : ι) :
    few B (fun j => stamp (kind j)) (2*n) n i ≤
      (99997/100000:ℝ)^n * scores (kind i) (slot i) := by
  refine even_bound B _ (fun j => (scores (kind j) (slot j) : ℝ)) ?_ ?_ n i
  · intro j
    exact_mod_cast (certificate (kind j) (slot j)).1
  · intro j
    rw [rows]
    have h := (certificate (kind j) (slot j)).2
    by_cases hj : kind j = 0
    · simp only [stamp, ite_eq_left hj, pow_one] at h ⊢
      have m : (199:ℝ) * rowNum (kind j) (slot j) * 100000 ≤
          200 * 184320000 * 99748 * (scores (kind j) (slot j) : ℝ) := by exact_mod_cast h
      linarith only [m]
    · simp only [stamp, ite_eq_right hj, pow_zero] at h ⊢
      have m : (200:ℝ) * rowNum (kind j) (slot j) * 100000 ≤
          200 * 184320000 * 99748 * (scores (kind j) (slot j) : ℝ) := by exact_mod_cast h
      linarith only [m]

-- For persistence, B retains just the copying children of aligned
-- copying parents. Conditional on a full list, later trials are independent.
def hit (p : ι → ℝ) : List ι → ℝ
  | [] => 0
  | i :: xs => p i + (1 - p i) * hit p xs

def reach (B : Law ι Ω) : ℕ → ι → ℝ
  | 0 => fun _ => 1
  | n+1 => fun i => B.avg fun k => hit (reach B n) (B.children i k)

theorem hit_valid (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (xs : List ι) :
    hit p xs ∈ Set.Icc (0:ℝ) 1 := by
  induction xs with
  | nil => simp [hit]
  | cons i xs ih =>
    rw [hit]
    have h := sub_nonneg.mpr (hp i).2
    exact ⟨add_nonneg (hp i).1 (mul_nonneg h ih.1), by
      linarith [mul_le_mul_of_nonneg_left ih.2 h]⟩

theorem reach_valid (B : Law ι Ω) (n : ℕ) (i : ι) :
    reach B n i ∈ Set.Icc (0:ℝ) 1 := by
  induction n generalizing i with
  | zero => simp [reach]
  | succ n ih =>
    have h (k) := hit_valid _ ih (B.children i k)
    rw [reach]
    constructor
    · simpa only [B.constant] using B.mono (fun k => (h k).1)
    · simpa only [B.constant] using B.mono (fun k => (h k).2)

theorem hit_lower (p w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (base : ∀ i, w i / 1000000000 ≤ p i) (xs : List ι)
    (cap : mass w xs ≤ 200000) : mass w xs / 1000200000 ≤ hit p xs := by
  induction xs with
  | nil => simp [mass,hit]
  | cons i xs ih =>
    rw [mass] at cap ⊢
    have tail : mass w xs ≤ 200000 := by linarith [hw i]
    have keep := sub_nonneg.mpr (hp i).2
    rw [hit]
    calc
      _ ≤ w i / 1000000000 + (1 - w i / 1000000000) * (mass w xs / 1000200000) := by
        linarith [mul_le_mul_of_nonneg_left tail (hw i)]
      _ ≤ p i + (1 - p i) * (mass w xs / 1000200000) := by
        linarith [mul_nonneg (sub_nonneg.mpr (base i))
          (show 0 ≤ 1 - mass w xs / 1000200000 by linarith)]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih tail) keep)

theorem survives (B : Law ι Ω) (w : ι → ℝ) (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 10000)
    (cap : ∀ i k, mass w (B.children i k) ≤ 200000)
    (grow : ∀ i, 10002/10000 * w i ≤ mean B w i) (n : ℕ) (i : ι) :
    w i / 1000000000 ≤ reach B n i := by
  induction n generalizing i with
  | zero =>
    rw [reach]
    linarith [(hw i).2]
  | succ n ih =>
    have hs := B.mono (fun k =>
      hit_lower _ _ (fun j => (hw j).1) (reach_valid B n) ih (B.children i k) (cap i k))
    simp only [div_eq_inv_mul, B.scale] at hs
    have g := grow i
    unfold mean at g
    rw [reach]
    linarith only [hs,g]

end KitGate
