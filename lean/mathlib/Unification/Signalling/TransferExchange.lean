import Unification.Signalling.TransferMutual

/-! Changing four outcome frequencies while preserving the first two moments. -/
namespace Unification.Signalling.TransferExchange
open Lean.Grind Std TransferMutual

def volume (a b c : Rat) := (b-a)*(c-a)*(c-b)

theorem positive (a b c : Rat) (ab : a < b) (bc : b < c) : 0 < volume a b c := by
  unfold volume
  exact Rat.mul_pos (Rat.mul_pos (by grind) (by grind)) (by grind)

-- Remove mass at a and c, add it at b and d.
def change (a b c d : Rat) (f : Rat → Rat) :=
  volume a c d*f b + volume a b c*f d - volume b c d*f a - volume a b d*f c

theorem preserved (a b c d : Rat) :
    change a b c d (fun _ => 1) = 0 ∧ change a b c d id = 0 ∧
    change a b c d (fun x => x*x) = 0 := by
  simp [change, volume]
  grind

theorem cubic (a b c d : Rat) (ab : a < b) (bc : b < c) (cd : c < d) :
    0 < change a b c d (fun x => x*x*x) := by
  have h : change a b c d (fun x => x*x*x) =
      volume a b c*(d-a)*(d-b)*(d-c) := by
    simp [change, volume]
    grind
  rw [h]
  exact Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (positive a b c ab bc)
    (by grind)) (by grind)) (by grind)

theorem fewer (a b c d : Rat) (ab : a < b) (bc : b < c) (cd : c < d) :
    change a b c d (fun x => if x < b then 1 else 0) < 0 := by
  have := positive b c d bc cd
  simp [change, ab, show ¬ b < b by grind, show ¬ c < b by grind, show ¬ d < b by grind]
  grind

-- A failing atom forces at least one interior donor by the moment identity.
theorem donor (n : Rat) (hn : 0 < n) (xs : List Rat)
    (mean : xs.sum = 0) (second : (xs.map (fun x => x*x)).sum = n*xs.length)
    (bad : ∃ x ∈ xs, x < -1) : ∃ y ∈ xs, -1 < y ∧ y < n := by
  have zero := expansion n xs
  rw [mean, second] at zero
  let f := fun x : Rat => (x+1)*(n-x)
  have neg : ∀ ys : List Rat, (∀ x ∈ ys, ¬(-1 < x ∧ x < n)) →
      (ys.map f).sum ≤ 0 ∧ ((∃ x ∈ ys, x < -1) → (ys.map f).sum < 0) := by
    intro ys avoid
    induction ys with
    | nil => simp
    | cons x ys ih =>
      have hx := avoid x (by simp)
      have rest := ih (by intro y hy; exact avoid y (by simp [hy]))
      have weak : f x ≤ 0 := by
        unfold f
        by_cases low : x ≤ -1
        · have := Rat.mul_nonneg (show 0 ≤ -(x+1) by grind) (show 0 ≤ n-x by grind)
          grind
        have := Rat.mul_nonneg (show 0 ≤ x+1 by grind) (show 0 ≤ x-n by grind)
        grind
      have strict : x < -1 → f x < 0 := by
        intro h
        unfold f
        have := Rat.mul_pos (show 0 < -(x+1) by grind) (show 0 < n-x by grind)
        grind
      simp only [List.map_cons, List.sum_cons]
      refine ⟨by grind, ?_⟩
      rintro ⟨y,hy,h⟩
      rcases List.mem_cons.mp hy with e | hy
      · subst y
        have := strict h
        grind
      have := rest.2 ⟨y,hy,h⟩
      grind
  refine Classical.byContradiction fun no => ?_
  have h := (neg xs (by grind)).2 bad
  unfold f at h
  grind

end Unification.Signalling.TransferExchange
