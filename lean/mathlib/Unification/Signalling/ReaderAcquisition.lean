import Unification.Signalling.AudienceFeedback

/-! Scores and expected input counts are scaled by 40000.
The finite policy bounds are checked in verify_reader_acquisition.py. -/
namespace Unification.Signalling.ReaderAcquisition

def rowGain : Int := AudienceFeedback.policy 1 1 false false true false

theorem row_value : rowGain = 178430 := AudienceFeedback.persistent.1

/-- For installed price a/d and read price b/d, a first profitable
row pays even when the four installed inputs must all be acquired. -/
abbrev enters (a b d : Int) : Prop := 160000*a+75000*b < rowGain*d
abbrev retained (a b d : Int) : Prop := 160000*a+120000*b < 4*(rowGain*d)

theorem next_step (a b d extra : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (small : extra ≤ 35000) (h : enters a b d) : extra*b < rowGain*d := by
  have hle := Int.mul_le_mul_of_nonneg_right small hb
  unfold enters at h
  omega

theorem entry_suffices (a b d : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : enters a b d) : retained a b d := by
  unfold enters at h
  unfold retained
  omega

/-- A supporting line for the finite cost frontier. If a competing
policy has positive gross benefit g and read count r, the enumerator
checks g ≤ 713720, 120000*g ≤ 713720*r and the same installed cost.
It cannot beat both the full policy and the zero-cost baseline. -/
theorem frontier (g r a b d : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (cap : g ≤ 713720) (slope : 120000*g ≤ 713720*r) :
    g*d-160000*a-r*b ≤ 0 ∨
    g*d-160000*a-r*b ≤ 713720*d-160000*a-120000*b := by
  have scaled := Int.mul_le_mul_of_nonneg_right slope hb
  by_cases high : 713720*d ≤ 120000*b
  · left
    have u := Int.mul_le_mul_of_nonneg_left high hg
    grind
  · right
    have u := Int.mul_le_mul_of_nonneg_left (show 120000*b ≤ 713720*d by omega)
      (show 0 ≤ 713720-g by omega)
    grind

theorem contrast_at_two :
    ¬ enters 2 0 1 ∧ retained 2 0 1 ∧ enters 0 2 1 ∧ retained 0 2 1 := by decide

theorem trap_at_three : ¬ enters 0 3 1 ∧ retained 0 3 1 := by decide

theorem local_persistence_at_six :
    ¬ retained 0 6 1 ∧ 5000*6 < rowGain := by decide

end Unification.Signalling.ReaderAcquisition
