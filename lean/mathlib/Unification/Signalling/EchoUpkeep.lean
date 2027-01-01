import Unification.Signalling.EchoSeed

/-! Compare a bounded phase register with a lottery over fixed voting times. -/
namespace Unification.Signalling.EchoUpkeep

-- B runs, J upgrades from one vote to two. Each upgrade buys two more reads.
-- x and x+g are fixed success counts, x+a is the memory policy score.
theorem surplus (B J x g a : Nat) (h : J ≤ B) :
    (B-J)*x + J*(x+g) < B*(x+a) ↔ J*g < B*a := by
  have hx : (B-J)*x + J*x = B*x := by rw [← Nat.add_mul, Nat.sub_add_cancel h]
  simp only [Nat.mul_add]
  omega

-- Scale an affine upper certificate to integer units. Each entry is a
-- vote count for one run, repeated entries implement rational weights.
theorem envelope (f : Nat → Nat) (a b : Nat) (xs : List Nat)
    (h : ∀ i ∈ xs, f i ≤ a + b*i) :
    (xs.map f).sum ≤ xs.length*a + b*xs.sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have hi := h i (by simp)
    have ht := ih (fun j hj => h j (by simp [hj]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul,
      Nat.one_mul, Nat.mul_add]
    omega

-- Two allowed lifetimes. The additional success must outweigh the
-- improvement available from buying more fixed votes with the same funds.
theorem longer (B L r g a d k : Nat) :
    2*B*(a+d) + L*r*g > 2*B*a + (L+k)*r*g ↔ 2*B*d > k*r*g := by
  simp only [Nat.mul_add, Nat.add_mul]
  omega

end Unification.Signalling.EchoUpkeep
