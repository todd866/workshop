import Unification.Signalling.TransferInheritance

/-! Competition between inherited copying rules in a common recruitment pool. -/
namespace Unification.Signalling.TransferLinkage
open Lean.Grind Std

-- N and D are relative numbers and their signed difference. The
-- reference is a lineage whose newborns are balanced each generation.
def update (s r c N D A B : Rat) : Prop :=
  (1+c)*A = N+s*D ∧ (1+c)*B = r*(D+s*N)

theorem balanced (s r c A B : Rat) (h : update s r c 1 0 A B) :
    (1+c)*A = 1 ∧ (1+c)*B = r*s := by unfold update at h; grind

-- The inherited contrast follows the previously derived frequency rule.
theorem frequency (s r c N D A B x y : Rat) (h : update s r c N D A B)
    (start : D = N*x) (finish : B = A*y) (pos : 0 < N) :
    TransferInheritance.step s r x y := by
  unfold TransferInheritance.step
  obtain ⟨h₁,h₂⟩ := h
  rw [start] at h₁ h₂
  rw [finish] at h₂
  have := congrArg (fun w => w*y) h₁
  have eq : N*(y*(1+s*x)-r*(x+s)) = 0 := by grind
  have := Rat.mul_eq_zero.mp eq
  grind

def margin (s r c : Rat) := r*s^2-c*(1+c-r)
def weight (s r c N D : Rat) := (1+c-r)*N+s*D

theorem change (s r c N D A B : Rat) (h : update s r c N D A B) :
    (1+c)*(weight s r c A B - weight s r c N D) = margin s r c*N := by
  obtain ⟨h₁,h₂⟩ := h
  have := congrArg (fun w => (1+c-r)*w) h₁
  have := congrArg (fun w => s*w) h₂
  unfold weight margin
  grind

theorem bounds (s r c N D : Rat) (hs : 0 ≤ s) (lo : -N ≤ D) (hi : D ≤ N) :
    (1+c-r-s)*N ≤ weight s r c N D ∧
    weight s r c N D ≤ (1+c-r+s)*N := by
  have := Rat.mul_nonneg hs (show 0 ≤ N+D by grind)
  have := Rat.mul_nonneg hs (show 0 ≤ N-D by grind)
  unfold weight
  grind

theorem reversal (s q c : Rat) (hq : 0 < q) (hs : 0 < s) (hc : 0 ≤ c) :
    margin s (-q) c < 0 := by
  have := Rat.mul_pos hq (Rat.mul_pos hs hs)
  have := Rat.mul_nonneg hc (show 0 ≤ 1+c+q by grind)
  unfold margin
  grind

-- The upper bound on weight converts its signed change into a
-- multiplicative comparison. For loss use the same identity in reverse.
theorem geometric (s r c N D A B : Rat) (h : update s r c N D A B)
    (hs : 0 ≤ s) (lo : -N ≤ D) (hi : D ≤ N) :
    let w := weight s r c N D
    let delta := weight s r c A B - w
    let M := (1+c-r+s)*(1+c)
    (0 ≤ margin s r c → margin s r c*w ≤ M*delta) ∧
    (margin s r c ≤ 0 → M*delta ≤ margin s r c*w) := by
  have eq := congrArg (fun x => (1+c-r+s)*x) (change s r c N D A B h)
  have cap : 0 ≤ (1+c-r+s)*N - weight s r c N D := by
    have := (bounds s r c N D hs lo hi).2
    grind
  dsimp only
  constructor
  · intro good
    have := Rat.mul_nonneg good cap
    grind
  · intro bad
    have := Rat.mul_nonneg (show 0 ≤ -margin s r c by grind) cap
    grind

end Unification.Signalling.TransferLinkage
