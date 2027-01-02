import Mathlib

namespace RayQuartet
variable {G : Type} [AddCommGroup G]

def tag (a b c d : G) := a+b-c-d

theorem drift (a b c d x y z w : G) (h : x+y = z+w) :
    tag (a+x) (b+y) (c+z) (d+w) = tag a b c d := by
  unfold tag
  rw [show a+x+(b+y)-(c+z)-(d+w) = a+b-c-d+(x+y-(z+w)) by abel, h]
  simp

theorem port (a b x : G) : (a+x)-(b+x) = a-b := by abel

theorem collect (a b c d i j k l e : G) :
    e+(a-i)+(b-j)-(c-k)-(d-l) = e + tag a b c d - tag i j k l := by
  unfold tag
  abel

theorem writeTag (s i j k l e : G) :
    tag (i+(e+s-tag i j k l)) j k l = e+s := by
  unfold tag
  abel

theorem undo (s i j k l e : G) :
    let h := e+s-tag i j k l
    (i+h-h, h-s+tag (i+h-h) j k l) = (i,e) := by
  dsimp
  simp only [add_sub_cancel_right]
  exact Prod.ext rfl (by dsimp; abel)

theorem fibre (s j k l : G) : ∃! i, tag i j k l = s := by
  refine ⟨s-j+k+l, ?_, ?_⟩
  · unfold tag
    abel
  · intro i h
    rw [← h]
    unfold tag
    abel

theorem capacity [Fintype G] {B : Type} [Fintype B]
    (out : G → G) (stash : G → B) (j k l s : G)
    (fixed : ∀ i, tag (out i) j k l = s)
    (rev : Function.Injective (fun i => (out i, stash i))) :
    Fintype.card G ≤ Fintype.card B := by
  apply Fintype.card_le_of_injective stash
  intro a b h
  apply rev
  exact Prod.ext ((fibre s j k l).unique (fixed a) (fixed b)) h

theorem energy (x y E : ℝ) (h : x^2+y^2 = 1) :
    E*((1+x)^2+y^2)/4 = E*(1+x)/2 := by
  linear_combination (E/4)*h

theorem payoff (E c x : ℝ) : E/2 < E*(1+x)/2-c ↔ 2*c < E*x := by
  constructor <;> intro h <;> linarith

end RayQuartet
