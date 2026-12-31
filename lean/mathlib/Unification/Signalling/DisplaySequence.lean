import Unification.Signalling.JointQuestions

/-! Fixed order, arbitrary polarity and the two-question ecological balance.
Scores count recognitions in 70 samples. A polarity swap exchanges the
recognised and missed balanced words under the singleton adoption policy. -/
namespace Unification.Signalling.DisplaySequence

/-- Full readers are one third. The two polarities occur u and v times.
Of 24 balanced informative samples, a favour the first and b the second. -/
def favours (u v a b : Nat) : Prop :=
  25*70*(3*(u+v)) < 37*(56*(u+v)+2*((32+a)*u+(32+b)*v))

theorem fixed (a : Nat) : favours 1 0 a (24-a) ↔ 11 ≤ a := by
  unfold favours
  omega

theorem balanced (a b : Nat) (h : a+b=24) : favours 1 1 a b := by
  unfold favours
  have prior := JointQuestions.two_question_balance 1 2 (by decide) (by decide)
  omega

/-- Both extreme orderings are attained by grouping the two parity
classes. The interval is open because the comparison is strict. -/
theorem robust (u v : Nat) :
    (∀ a b : Nat, a+b=24 → favours u v a b) ↔
      135*(u+v) < 296*u ∧ 135*(u+v) < 296*v := by
  constructor
  · intro h
    have l := h 24 0 rfl
    have r := h 0 24 rfl
    unfold favours at l r
    omega
  · rintro ⟨hu,hv⟩ a b hab
    unfold favours
    rw [Nat.add_mul, Nat.add_mul 32 b]
    have hu' := Nat.mul_lt_mul_of_pos_left hu (show 0 < 24 by decide)
    have hv' := Nat.mul_lt_mul_of_pos_left hv (show 0 < 24 by decide)
    rcases Nat.le_total u v with h | h
    · have bound := Nat.mul_le_mul_left b h
      have eq := congrArg (fun n => n*u) hab
      change (a+b)*u = 24*u at eq
      rw [Nat.add_mul] at eq
      omega
    · have bound := Nat.mul_le_mul_left a h
      have eq := congrArg (fun n => n*v) hab
      change (a+b)*v = 24*v at eq
      rw [Nat.add_mul] at eq
      omega

end Unification.Signalling.DisplaySequence
