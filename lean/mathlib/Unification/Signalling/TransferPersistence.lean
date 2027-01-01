import Unification.Signalling.TransferLinkage

/-! Persistence of a common environment and growth of relative numbers. -/
namespace Unification.Signalling.TransferPersistence
open Lean.Grind Std TransferLinkage

theorem average (s q c p N D A B X Y : Rat)
    (stay : update s q c N D A B) (flip : update s (-q) c N D X Y) :
    update s ((2*p-1)*q) c N D (p*A+(1-p)*X) (p*B+(1-p)*Y) := by
  obtain ⟨a,b⟩ := stay
  obtain ⟨x,y⟩ := flip
  have := congrArg (fun w => p*w) a
  have := congrArg (fun w => p*w) b
  have := congrArg (fun w => (1-p)*w) x
  have := congrArg (fun w => (1-p)*w) y
  unfold update
  grind

theorem cutoff (s q c p : Rat) :
    0 < margin s ((2*p-1)*q) c ↔
    c*(1+c)+q*(s^2+c) < 2*p*q*(s^2+c) := by
  unfold margin
  grind

-- Exact copying. The two fixed classes exchange labels on reversal.
theorem intact (s c N D A B : Rat) (h : update s 1 c N D A B) :
    (1+c)*(A+B) = (1+s)*(N+D) ∧ (1+c)*(A-B) = (1-s)*(N-D) := by
  unfold update at h
  grind

theorem exchanged (s c N D A B : Rat) (h : update s (-1) c N D A B) :
    (1+c)*(A-B) = (1+s)*(N+D) ∧ (1+c)*(A+B) = (1-s)*(N-D) := by
  unfold update at h
  grind

-- Denominator-cleared order of the contrast update for interval bounds.
theorem order (s q x y u v : Rat)
    (a : TransferInheritance.step s q x u) (b : TransferInheritance.step s q y v)
    (lo : 0 < 1+s*x) (hi : 0 < 1+s*y) (xy : x ≤ y)
    (hq : 0 ≤ q) (hs : 0 ≤ 1-s^2) : u ≤ v := by
  have eq := TransferInheritance.separation s q x y u v a b
  have := Rat.mul_nonneg (Rat.mul_nonneg hq hs) (show 0 ≤ y-x by grind)
  refine Classical.byContradiction fun bad => ?_
  have := Rat.mul_pos (Rat.mul_pos (show 0 < u-v by grind) lo) hi
  grind

end Unification.Signalling.TransferPersistence
