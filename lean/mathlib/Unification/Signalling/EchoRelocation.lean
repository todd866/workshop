import Unification.Signalling.EchoContext

/-! Relocating the two units between the resident write and the first contest.
At fixed marginal movement, increasing joint movement transfers equal mass
from both middle sites to the near and far sites. -/
namespace Unification.Signalling.EchoRelocation
open EchoContext EchoResetInvasion

def contrast (f : Law → Int) (n : Nat) :=
  f (run .near n).1 - 2*f (run .middle n).1 + f (run .far n).1

def effect (n : Nat) := total .near n - 2*total .middle n + total .far n

theorem update (n : Nat) :
    contrast Law.d (n+1) = 524288*contrast Law.d n ∧
    contrast Law.a (n+1) = 262711*contrast Law.d n -
      1134*contrast Law.a n + 567*contrast Law.b n ∧
    contrast Law.b (n+1) = 229321*contrast Law.d n +
      1134*contrast Law.a n + 31689*contrast Law.b n ∧
    effect (n+1) = 524288*(effect n + 80814*contrast Law.a n -
      84855*contrast Law.b n) := by
  simp only [contrast, effect, total, run, step, gap, ite_true]
  omega

-- A cone for differences of conditional laws. It controls the effect
-- of moving together even when all couplings favour the same reader.
theorem persistence (n : Nat) :
    contrast Law.d (n+1) = 0 ∧ contrast Law.a (n+1) ≤ 0 ∧
    contrast Law.b (n+1) < 2*contrast Law.a (n+1) ∧
    0 < effect (n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨hd,ha,hb,hg⟩ := update (n+1)
    omega

-- Counts out of d. Each unit moves m times, both move j times.
def score (n : Nat) (d m j : Int) :=
  (d-2*m+j)*total .near n + 2*(m-j)*total .middle n + j*total .far n

theorem increasing (n : Nat) (d m j k : Int) (h : j < k) :
    score (n+1) d m j < score (n+1) d m k := by
  have pos := Int.mul_pos (show 0 < k-j by omega) (persistence n).2.2.2
  have eq : score (n+1) d m k - score (n+1) d m j =
      (k-j)*effect (n+1) := by
    unfold score effect
    simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add,
      Int.mul_assoc, Int.mul_left_comm k 2, Int.mul_left_comm j 2]
    omega
  omega

theorem reversal : score 1 256 80 25 < 0 ∧ 0 < score 1 256 80 80 := by decide

theorem threshold (d m j : Int) :
    0 < score 1 d m j ↔ 0 < 1771693299*d - 5849903052*m + 375737292*j := by
  have ⟨a,b,c⟩ := two
  rw [score, a,b,c]
  omega

-- At movement 5/16, use a common coin on r out of t trials and
-- independent coins otherwise. The joint count is 25*t + 55*r.
theorem common_coin (t r : Int) :
    0 < score 1 (256*t) (80*t) (25*t+55*r) ↔
      5045327316*t < 20665551060*r := by
  rw [threshold]
  omega

-- If the resident's error drops, a strict increase in relative gain
-- makes the absolute reduction even greater for the variant.
theorem both (r v r' v' : Int) (h : r' < r) (g : r-v < r'-v') :
    v' < v ∧ r-r' < v-v' := by omega

end Unification.Signalling.EchoRelocation
