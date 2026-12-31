import Unification.Signalling.AssociationSteps

/-! Selection for a third bit given the finite task scores in verify_joint_questions.py. -/
namespace Unification.Signalling.JointQuestions

/-- i full and j partial readers. Of d equally weighted tasks, t demand
three correct answers and the rest demand two. Scores use units of 1/(32d).
The common two-bit fee cancels. Interpret with t ≤ d, d and i+j positive. -/
def wins (i j t d : Nat) : Prop :=
  AssociationSteps.pays 1 10 ((29*d-t)*(i+j)) (32*d*(i+j))
    (32*d*i+(29*d-t)*j)

theorem two_only (i j : Nat) : wins i j 0 1 ↔ 2*i < j := by
  unfold wins AssociationSteps.pays
  omega

theorem fixation (t d : Nat) (h : t ≤ d) : wins 1 0 t d ↔ d < 5*t := by
  unfold wins AssociationSteps.pays
  omega

theorem rare (t d : Nat) (h : t ≤ d) (hd : 0 < d) : wins 0 1 t d := by
  unfold wins AssociationSteps.pays
  omega

theorem at_display_boundary (t d : Nat) (h : t ≤ d) :
    wins 125 23 t d ↔ 227*d < 1503*t := by
  unfold wins AssociationSteps.pays
  omega

theorem three_only (i j : Nat) (h : 0 < i+j) : wins i j 1 1 := by
  unfold wins AssociationSteps.pays
  omega

theorem separate_credit (i j : Nat) (h : 0 < i+j) :
    ¬ AssociationSteps.pays 1 10 (61*(i+j)) (64*(i+j)) (64*i+61*j) := by
  unfold AssociationSteps.pays
  omega

/-- A partial reader adopts only on singleton records. Among 70 samples
the full reader succeeds 56 times and the partial reader 44 times
on average over order. Compare a matched gap of 37/125 to 1/5. -/
theorem partial_display (i j : Nat) :
    25*70*(i+j) < 37*(56*i+44*j) ↔ 61*(i+j) < 222*i := by omega

theorem two_question_balance (i j : Nat) (h : 0 < i+j) (balance : j = 2*i) :
    25*70*(i+j) < 37*(56*i+44*j) := by omega

end Unification.Signalling.JointQuestions
