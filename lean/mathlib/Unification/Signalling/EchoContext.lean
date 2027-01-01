import Unification.Signalling.EchoResetInvasion

/-! Which relation between a starting bit and a resource survives relocation? -/
namespace Unification.Signalling.EchoContext
open EchoResetInvasion

-- Symmetrised conditional law immediately after the tied first write.
-- The first decision ties. The two middle positions share one law.
inductive Site where
  | near | middle | far

def initial : Site → Law
  | .near => ⟨262711,229321,524288⟩
  | .middle => ⟨261577,262711,524288⟩
  | .far => ⟨262711,293833,524288⟩

-- n further decisions after the tie. Scale accumulated gap by
-- 4194304 * (524288 ^ (n+1)).
def run (s : Site) : Nat → Law × Int
  | 0 => (initial s, 0)
  | n+1 =>
    let (v,g) := run s n
    (step true v, 524288 * (g + gap true v))

def total (s : Site) (n : Nat) := (run s n).2

theorem two :
    total .near 1 = 524288 * 1771693299 ∧
    total .middle 1 = -524288 * 1153258227 ∧
    total .far 1 = -524288 * 3702472461 := by decide

def shuffled (n : Nat) := total .near n + 2*total .middle n + total .far n

theorem independence :
    shuffled 1 < 0 ∧ shuffled 2 < 0 ∧ shuffled 3 < 0 ∧ 0 < shuffled 4 := by
  decide

-- r/d is the fraction retaining the resident relation. The rest are shuffled.
def mix (n : Nat) (r d : Int) :=
  4*r*total .near n + (d-r)*shuffled n

theorem thresholds (r d : Int) (hr : 0 ≤ r) (hp : 0 < d) :
    (0 < mix 1 r d ↔ 117702656*d < 314557467*r) ∧
    (0 < mix 2 r d ↔ 40960827588608*d < 174546432321177*r) ∧
    (0 < mix 3 r d ↔ 2690943381134376960*d < 30606093695952953633*r) ∧
    0 < mix 4 r d := by
  simp only [mix, shuffled, total, run, initial, gap, step, ite_true]
  omega

theorem increasing (s : Site) (n : Nat) :
    inside (run s (3+n)).1 ∧ 0 < gap true (run s (3+n)).1 := by
  have box : inside (run s (3+n)).1 := by
    induction n with
    | zero => unfold inside; cases s <;> decide
    | succ n ih => exact closed true _ ih
  exact ⟨box, by simp [inside, gap] at *; omega⟩

theorem sharp : total .far 9 < 0 := by decide

theorem stable (s : Site) (n : Nat) :
    inside (run s (10+n)).1 ∧ 0 < total s (10+n) := by
  induction n with
  | zero =>
    unfold inside total
    cases s <;> decide
  | succ n ih =>
    have pos : 0 < gap true (run s (10+n)).1 := by
      have h := ih.1
      simp [gap, inside] at *
      omega
    refine ⟨closed true _ ih.1, ?_⟩
    have prev := ih.2
    unfold total at *
    rw [Nat.add_succ, run]
    simp only
    omega

-- Nonnegative weights with a common denominator, middle sites pooled.
theorem all_contexts (x y z n : Nat) (h : 0 < x+y+z) :
    0 < (x:Int)*total .near (10+n) + (y:Int)*total .middle (10+n) +
        (z:Int)*total .far (10+n) := by
  have term (k : Nat) (s : Site) : (k:Int) ≤ (k:Int)*total s (10+n) := by
    have hp := (stable s n).2
    have t := Int.mul_le_mul_of_nonneg_left (show 1 ≤ total s (10+n) by omega)
      (Int.natCast_nonneg k)
    simpa using t
  have a := term x .near
  have b := term y .middle
  have c := term z .far
  omega

end Unification.Signalling.EchoContext
