import Unification.Signalling.TransferMisreading
namespace Unification.Signalling.TransferFounders
def founderGain840 (a b c d k : Int) : Int := 840 * a + 40 * (b + c - a) * (k - 1) + (d - 2 * b) * (k - 1) * (k - 2)
def sharerGain840 (a b c d k : Int) : Int := 40 * (c - a) * k + (d - 2 * b) * k * (k - 1)
open Unification.Signalling.TransferMisreading

theorem founder_algebra (a b c d k m : Int) :
    founderGain840 a b c d 1 = 840 * a ∧
    founderGain840 a b c d 22 = 840 * c + 420 * d ∧
    sharerGain840 a b c d 0 = 0 ∧
    k * founderGain840 a b c d k + (22 - k) * sharerGain840 a b c d k = 840 * c * k + 20 * d * k * (k - 1) ∧
    founderGain840 a b c d (m + 1) - sharerGain840 a b c d m = 840 * a + 40 * b * m ∧
    founderGain840 a b c d k = qeval (d - 2 * b) (42 * b + 40 * c - 40 * a - d) (840 * a) (k - 1) 1 ∧
    21 * founderGain840 a b c d k = 40 * a * ((22 - k) * (22 - k)) +
      (40 * a + 42 * b + 40 * c - d) * ((22 - k) * (k - 1)) + (40 * c + 20 * d) * ((k - 1) * (k - 1)) := by
  dsimp [founderGain840, sharerGain840, qeval]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
theorem iid_expected_check (a b c d r q : Int) :
    840 * a * q * q + 40 * (b + c - a) * (21 * q * r) + (d - 2 * b) * (420 * r * r) =
      420 * ((2 * c * q * r + d * r * r) + 2 * (q - r) * (q * a + b * r)) ∧
    40 * (c - a) * (21 * q * r) + (d - 2 * b) * (420 * r * r) =
      420 * ((2 * c * q * r + d * r * r) - 2 * r * (q * a + b * r)) := by
  constructor <;> grind

-- Linear terms use the mean of the two intercepts. The symmetric
-- interaction terms are evaluated on the two different rules.
theorem pair_split (a b c d k : Int) :
    founderGain840 a b c d k =
    40*((22-k)*a+(k-1)*c) + (k-1)*(2*(22-k)*b+(k-2)*d) := by
  unfold founderGain840
  grind

end Unification.Signalling.TransferFounders
