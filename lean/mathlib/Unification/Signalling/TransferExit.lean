import Unification.Signalling.TransferInsurance

namespace Unification.Signalling.TransferExit

open Unification.Signalling.TransferSolvency

/-- Both members see the two private alternatives before consenting. -/
def reply (own other shared : Int) : Int :=
  if max own other ≤ shared then shared else own

theorem individual_bound (own other shared : Int) :
    own ≤ reply own other shared := by
  unfold reply
  split <;> omega

theorem gain (own other shared : Int) :
    own < reply own other shared ↔ own < shared ∧ other ≤ shared := by
  unfold reply
  split <;> omega

/-- Forgone joint surplus under a unilateral veto. -/
theorem veto (a b v : Int) (h : v < b) (hs : a+b < 2*v) :
    reply a b v + reply b a v < 2*v ∧ a < v := by
  unfold reply
  split <;> split <;> omega

/-- One backward step. Each outcome specifies both private next states
and the next state after pooling. -/
theorem continuation_bound {S O : Type} (os : List O) (w : O → Int)
    (hw : ∀ o ∈ os, 0 ≤ w o) (privateValue jointValue : S → Int)
    (left right pooled : O → S) (now : Int) :
    now + weightedSum os w (fun o => privateValue (left o)) ≤
    now + weightedSum os w (fun o => reply (privateValue (left o))
      (privateValue (right o)) (jointValue (pooled o))) := by
  exact Int.add_le_add_left
    (weightedSum_le os w _ _ hw (fun _ _ => individual_bound _ _ _)) _

def strictReply (own other shared : Int) : Int :=
  if max own other < shared then shared else own

/-- If the better private alternative matches the shared value,
only the weaker party can benefit from accepting a tie. -/
theorem bridge (a b : Int) (h : a < b) :
    reply a b b = b ∧ reply b a b = b ∧ strictReply a b b = a := by
  unfold reply strictReply
  simp <;> omega

/-- With increasing private value, splitting the combined balance
cannot strictly beat both private options without future joint gains. -/
theorem strict_exit (v : Int → Int) (mono : ∀ x y, x ≤ y → v x ≤ v y)
    (i j k : Int) (hk : k ≤ max i j) :
    strictReply (v i) (v j) (v k) = v i := by
  unfold strictReply
  by_cases h : k ≤ i
  · have := mono k i h
    split <;> omega
  · have := mono k j (by omega)
    split <;> omega

end Unification.Signalling.TransferExit
