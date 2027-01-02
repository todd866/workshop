import Unification.Signalling.TransferContestScale
namespace Unification.Signalling.TransferConversion
-- E z acts on a probability increment by the odds multiplier at score z.
-- This part works with real increments as well as rational ones.
section
variable {α : Type} (E : Int → α → α)
    (unit : ∀ x, E 0 x = x)
    (compose : ∀ u v x, E (u+v) x = E u (E v x))

include unit compose in
theorem incrementChain (n : Nat) (gap : Nat → Int) (inc : Nat → α)
    (step : ∀ i, i < n → inc i = E (gap i) (inc (i+1))) :
    inc 0 = E (TransferRepertoire.sum n gap) (inc n) := by
  induction n with
  | zero => simp [TransferRepertoire.sum, unit]
  | succ n ih =>
    rw [ih (fun i hi => step i (by omega)), step n (by omega)]
    simp only [TransferRepertoire.sum, compose]

include unit compose in
theorem unequalScales (a b c d localWeight externalWeight : Int) (inc : Nat → α)
    (step : ∀ i, i < 21 → inc i = E (localWeight *
      (TransferFounders.founderGain840 a b c d ((i : Int)+1) -
       TransferFounders.sharerGain840 a b c d ((i : Int)+1))) (inc (i+1))) :
    E (externalWeight * TransferFounders.founderGain840 a b c d 22) (inc 0) =
    E (localWeight * (840*(22*a+11*b)) + (externalWeight-localWeight) *
       TransferFounders.founderGain840 a b c d 22) (inc 21) := by
  let g := fun i : Nat => TransferFounders.founderGain840 a b c d ((i : Int)+1) -
      TransferFounders.sharerGain840 a b c d ((i : Int)+1)
  have h : TransferRepertoire.sum 21 g + TransferFounders.founderGain840 a b c d 22 =
      840*(22*a+11*b) := TransferContestScale.founder_contest_scale a b c d
  rw [incrementChain E unit compose 21 (fun i => localWeight*g i) inc step,
      ← compose, TransferRepertoire.sum_mul_left, ← h]
  congr 1
  grind
end

open Lean.Grind Std
def contestGap (a b c d : Int) (i : Nat) : Int :=
  TransferFounders.founderGain840 a b c d ((i : Int) + 1) -
    TransferFounders.sharerGain840 a b c d ((i : Int) + 1)
def ratioList (e : Int → Rat) : Nat → (Nat → Int) → List Rat
  | 0, _ => []
  | n + 1, g => e (-g 0) :: ratioList e n (fun i => g (i + 1))
def contestRatios (e : Int → Rat) (a b c d : Int) : List Rat :=
  ratioList e 21 (contestGap a b c d)
def listProd : List Rat → Rat
  | [] => 1
  | r :: rs => r * listProd rs
theorem ratioList_length (e : Int → Rat) (n : Nat) (g : Nat → Int) :
    (ratioList e n g).length = n := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => rw [ratioList, List.length_cons, ih]
theorem ratioList_pos (e : Int → Rat) (he : ∀ z, 0 < e z) (n : Nat) (g : Nat → Int) :
    ∀ r ∈ ratioList e n g, 0 < r := by
  induction n generalizing g with
  | zero => simp [ratioList]
  | succ n ih => simp [ratioList]; exact ⟨he (-g 0), ih (fun i => g (i + 1))⟩
theorem sum_shift (n : Nat) (g : Nat → Int) :
    TransferRepertoire.sum (n + 1) g = g 0 + TransferRepertoire.sum n (fun i => g (i + 1)) := by
  induction n with
  | zero => simp only [TransferRepertoire.sum]; omega
  | succ n ih => simp only [TransferRepertoire.sum] at ih ⊢; omega
theorem listProd_ratioList (e : Int → Rat) (he0 : e 0 = 1)
    (headd : ∀ u v, e (u + v) = e u * e v) (n : Nat) (g : Nat → Int) :
    listProd (ratioList e n g) = e (-TransferRepertoire.sum n g) := by
  induction n generalizing g with
  | zero =>
    simp only [ratioList, listProd, TransferRepertoire.sum]
    rw [show -(0 : Int) = 0 by omega, he0]
  | succ n ih =>
    rw [ratioList, listProd, ih (fun i => g (i + 1)), sum_shift,
      show -(g 0 + TransferRepertoire.sum n (fun i => g (i + 1))) =
        -g 0 + -TransferRepertoire.sum n (fun i => g (i + 1)) by omega, headd]
theorem balanced_end (rs : List Rat) (f : Nat → Rat) (h : TransferSpread.balanced rs f) :
    f (rs.length + 1) - f rs.length = listProd rs * (f 1 - f 0) := by
  induction rs generalizing f with
  | nil => simp only [listProd, List.length_nil]; grind
  | cons r rs ih =>
    rw [TransferSpread.balanced] at h
    have a := ih (fun i => f (i + 1)) h.2
    have b := congrArg (fun z => listProd rs * z) h.1
    rw [listProd, List.length_cons]; grind
theorem pos_of_mul_eq_one {u v : Rat} (hu : 0 < u) (h : u * v = 1) : 0 < v := by
  refine Classical.byContradiction fun bad => ?_
  have := Rat.mul_nonneg (show 0 ≤ u by grind) (show 0 ≤ -v by grind)
  grind
theorem transfer_conversion (e : Int → Rat) (he0 : e 0 = 1)
    (headd : ∀ u v, e (u + v) = e u * e v) (hepos : ∀ z, 0 < e z)
    (a b c d : Int) (f : Nat → Rat)
    (hbal : TransferSpread.balanced (contestRatios e a b c d) f)
    (hzero : f 0 = 0) (hfull : f 22 = 1) :
    0 < f 1 ∧ 0 < 1 - f 21 ∧
    e (TransferFounders.founderGain840 a b c d 22) * f 1 =
      e (840 * (22 * a + 11 * b)) * (1 - f 21) := by
  have h21 : (contestRatios e a b c d).length = 21 := ratioList_length e 21 (contestGap a b c d)
  have h22 : (contestRatios e a b c d).length + 1 = 22 := by rw [h21]
  have hfix := TransferSpread.fixation (contestRatios e a b c d) f hbal hzero (by rw [h22]; exact hfull)
  have hnorm := TransferSpread.positive (contestRatios e a b c d) (ratioList_pos e hepos 21 (contestGap a b c d))
  have hf1 : 0 < f 1 := pos_of_mul_eq_one hnorm hfix
  have hend := balanced_end (contestRatios e a b c d) f hbal
  rw [h22, h21, hfull, hzero, contestRatios, listProd_ratioList e he0 headd] at hend
  have hdiff : 1 - f 21 = e (-TransferRepertoire.sum 21 (contestGap a b c d)) * f 1 := by grind
  have h1f21 : 0 < 1 - f 21 := by rw [hdiff]; exact Rat.mul_pos (hepos _) hf1
  have hscale : TransferRepertoire.sum 21 (contestGap a b c d) +
      TransferFounders.founderGain840 a b c d 22 = 840 * (22 * a + 11 * b) :=
    TransferContestScale.founder_contest_scale a b c d
  have hmul := headd (840 * (22 * a + 11 * b)) (-TransferRepertoire.sum 21 (contestGap a b c d))
  rw [show 840 * (22 * a + 11 * b) + -TransferRepertoire.sum 21 (contestGap a b c d) =
    TransferFounders.founderGain840 a b c d 22 by omega] at hmul
  exact ⟨hf1, h1f21, by rw [hdiff]; grind⟩
end Unification.Signalling.TransferConversion
