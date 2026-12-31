import Unification.Signalling.ArrivalCycle

/-! A group harvests a unit packet if at least one member attends.
A copy changes orientation parity with probability q. -/
namespace Unification.Signalling.CycleInheritance
open ArrivalCycle WindowAction ReaderCompetition

def z : Rat := 41801/640000
def cut : Rat := 255311417/447563307
def critical : Rat := 4908410245682813/51815903924236023

theorem harvest : noneNow false (3/10) = z ∧ noneNow true (3/10) = 0 := by
  decide +kernel

theorem rank (p : Rat) :
    cheap ((1-p)*receipts false (3/10)+p*receipts true (3/10)) < gain steady 0
      ↔ cut < p := by
  have a : receipts false (3/10) = 3355593/1600000 := by decide +kernel
  have b : receipts true (3/10) = 323019/160000 := by decide +kernel
  rw [a,b,stationary.2.2]
  unfold cheap cut
  grind

def weight (p : Rat) := p+(1-p)*(1-z)
def offspring (q p : Rat) := p*(1-q)+(1-p)*(1-z)*q
def drift (q p : Rat) := offspring q p-p*weight p

theorem threshold (q : Rat) : 0 < drift q cut ↔ q < critical := by
  unfold drift offspring weight z cut critical
  grind

theorem direction (p : Rat) :
    drift 0 p = z*p*(1-p) := by
  unfold drift offspring weight
  grind

/-- Below the cut but above half, positive boundary drift supplies
a uniform lower bound on progress per generation. -/
theorem progress (p q r : Rat) (low : 1/2 ≤ p) (high : p ≤ cut)
    (hq : 0 ≤ q) (wins : 0 < drift q cut)
    (update : r*weight p = offspring q p) : p + drift q cut ≤ r := by
  have term := Rat.mul_nonneg (show 0 ≤ cut-p by grind)
    (show 0 ≤ z*(p+cut-1)+q*(2-z) by unfold z cut at *; grind)
  have order : drift q cut ≤ drift q p := by
    unfold drift offspring weight
    grind
  have w : 0 < weight p := by unfold weight z; grind
  have u : weight p ≤ 1 := by unfold weight z; unfold cut at high; grind
  have t := Rat.mul_nonneg (show 0 ≤ 1-weight p by grind)
    (show 0 ≤ drift q cut by grind)
  have eq : (r-p)*weight p = drift q p := by unfold drift; grind
  apply Classical.byContradiction
  intro bad
  have := Rat.mul_pos w (show 0 < p + drift q cut - r by grind)
  grind

/-- The cut cannot be crossed downwards when drift is positive,
or upwards when drift is nonpositive. -/
theorem boundary (p q : Rat) :
    (offspring q p - cut*weight p)*weight cut =
    drift q cut*weight p + (p-cut)*(1-2*q)*(1-z) := by
  unfold drift offspring weight
  grind

theorem blocked (p q r : Rat) (hp : 0 ≤ p) (h : p ≤ cut)
    (l : critical ≤ q) (u : q ≤ 1/2)
    (update : r*weight p = offspring q p) : r ≤ cut := by
  have b := boundary p q
  have w : 0 < weight p := by unfold weight z; grind
  have wc : 0 < weight cut := by decide +kernel
  have neg : drift q cut ≤ 0 := by have := threshold q; grind
  have a := Rat.mul_nonneg (show 0 ≤ -drift q cut by grind) (show 0 ≤ weight p by grind)
  have d := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ cut-p by grind)
    (show 0 ≤ 1-2*q by grind)) (show 0 ≤ 1-z by decide +kernel)
  apply Classical.byContradiction
  intro bad
  have := Rat.mul_pos (Rat.mul_pos (show 0 < r-cut by grind) w) wc
  grind

theorem stays (p q r : Rat) (h : cut ≤ p) (l : q < critical)
    (update : r*weight p = offspring q p) : cut < r := by
  have b := boundary p q
  have w : 0 < weight p := by unfold weight z; unfold cut at h; grind
  have wc : 0 < weight cut := by decide +kernel
  have a := Rat.mul_pos ((threshold q).mpr l) w
  have d := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ p-cut by grind)
    (show 0 ≤ 1-2*q by unfold critical at l; grind)) (show 0 ≤ 1-z by decide +kernel)
  apply Classical.byContradiction
  intro bad
  have := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ cut-r by grind)
    (show 0 ≤ weight p by grind)) (show 0 ≤ weight cut by grind)
  grind


/-- A finite sufficient horizon. The bound is needed only in the
direction with positive drift. -/
theorem crossing (p : Nat → Rat) (q : Rat) (l : 0 ≤ q) (u : q ≤ 1/2)
    (seed : p 0 = 1/2) (valid : ∀ n, 0 ≤ p n)
    (run : ∀ n, p (n+1)*weight (p n) = offspring q (p n))
    (N : Nat) (long : q < critical → cut < 1/2 + (N : Rat)*drift q cut) :
    cut < p N ↔ q < critical := by
  constructor
  · intro win
    apply Classical.byContradiction
    intro bad
    have all (n : Nat) : p n ≤ cut := by
      induction n with
      | zero => rw [seed]; decide +kernel
      | succ n ih => exact blocked _ _ _ (valid n) ih (by grind) u (run n)
    have := all N
    grind
  · intro good
    have pos := (threshold q).mpr good
    have grow (n : Nat) : cut < p n ∨ (1/2 ≤ p n ∧ 1/2 + (n : Rat)*drift q cut ≤ p n) := by
      induction n with
      | zero => right; rw [seed]; grind
      | succ n ih =>
        rcases ih with above | below
        · exact Or.inl (stays _ _ _ (by grind) good (run n))
        · by_cases high : cut ≤ p n
          · exact Or.inl (stays _ _ _ high good (run n))
          · have step := progress _ _ _ below.1 (by grind) l pos (run n)
            right
            rw [Rat.natCast_add]
            grind
    have := grow N
    have := long good
    grind

#print axioms crossing
end Unification.Signalling.CycleInheritance
