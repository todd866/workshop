import Unification.Signalling.ReaderStart

/-! Random encounters split incremental receipts equally on overlap.
Costs are paid by each participant. -/
namespace Unification.Signalling.ReaderCompetition
open ReaderStart

def steady : Rat := 153/14276
def gain (x overlap : Rat) := income x * (1-overlap/2) - bill x
def old (overlap : Rat) := 6 * (1-overlap/2) - 4
def gap (c p : Rat) := gain steady (c*p) - old (c*(1-p))
def share : Rat := 125/17984

theorem stationary :
    nextErr steady = steady ∧ income steady = 19050/3569 ∧
    gain steady 0 = 375/14276 := by decide +kernel

theorem rare (c : Rat) : 0 < gap c 0 ↔ 28177 < 42828*c := by
  have h := stationary.2.2
  unfold gap old
  rw [show c*0 = 0 by grind, h]
  grind

theorem common_pool (overlap : Rat) (u : overlap ≤ 1) :
    gain steady overlap < old overlap := by
  have a := stationary.2.1
  have b := stationary.2.2
  unfold gain old at *
  rw [a] at *
  grind

/-- An incumbent meets its own kind with overlap 2/3. A rare
entrant faces the actual cross-type overlap z. -/
theorem cross (z : Rat) :
    old (2/3) < gain steady z ↔ 12700*z < 125 := by
  have a := stationary.2.1
  have b := stationary.2.2
  unfold gain old at *
  rw [a] at *
  grind

theorem frequency (p : Rat) :
    gap (2/3) p = (13488/3569)*(share-p) := by
  have a := stationary.2.1
  have b := stationary.2.2
  unfold gap gain old share at *
  rw [a] at *
  grind

def step (p : Rat) := p+p*(1-p)*gap (2/3) p/4

theorem distance (p : Rat) :
    step p - share = (1-(3372/3569)*p*(1-p))*(p-share) := by
  unfold step
  rw [frequency]
  grind

theorem factor (p : Rat) (l : 0 < p) (u : p < 1) :
    0 < 1-(3372/3569)*p*(1-p) ∧ 1-(3372/3569)*p*(1-p) < 1 := by
  have a := Rat.mul_pos l (show 0 < 1-p by grind)
  have b := Rat.mul_pos l l
  grind

/-- The extra loss during entry telescopes over consecutive rounds. -/
theorem transient (x : Rat) :
    gain x 0 = 375/14276 - (1485/83)*(x-nextErr x) := by
  unfold gain income bill nextErr ImperfectReset.update ImperfectReset.miss
  grind

/-- A prepared entrant can finance the first encounter while
losing that comparison. Construction costs one unit here. -/
theorem entry :
    (prepare ≤ 432000/40000-1 ∧ ∀ n, funds n warm (432000/40000-1-prepare)) ∧
    gain warm 0 < old (2/3) ∧ old (2/3) < gain steady 0 := by
  rw [(handover 1).2.2]
  decide +kernel

end Unification.Signalling.ReaderCompetition
