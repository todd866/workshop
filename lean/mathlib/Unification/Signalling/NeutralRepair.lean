import Unification.Signalling.AsyncRoles

/-! A site flips when its incoming link is mismatched. This moves one
mismatch forward or clears a pair. No reverse transport is required. -/
namespace Unification.Signalling.NeutralRepair
open AsyncRoles

inductive Walk : List Bool → List Bool → Nat → Prop where
  | stop (xs) : Walk xs xs 0
  | step (pre post ys b k) :
      Walk (pre ++ false::(!b)::post) ys k →
      Walk (pre ++ true::b::post) ys (k+1)

theorem prefixZero {xs ys k} (h : Walk xs ys k) :
    Walk (false::xs) (false::ys) k := by
  induction h with
  | stop => exact .stop _
  | step pre post ys b k _ ih => exact .step (false::pre) post _ b _ ih

theorem parity {xs ys k} (h : Walk xs ys k) :
    ones ys ≤ ones xs ∧ ones ys % 2 = ones xs % 2 := by
  induction h with
  | stop => exact ⟨Nat.le_refl _,rfl⟩
  | step pre post ys b k _ ih =>
    have add (u v : List Bool) : ones (u ++ v) = ones u + ones v := by
      induction u with
      | nil => simp [ones]
      | cons a u i => simp [ones,i,Nat.add_assoc]
    cases b <;> simp [add,ones] at * <;> omega

/-- One traversal, excluding the wraparound site, is enough. -/
theorem sweep (a : Bool) (xs : List Bool) :
    ∃ ys k, Walk (a::xs) ys k ∧ k ≤ xs.length ∧ ones ys ≤ 1 := by
  induction xs generalizing a with
  | nil => exact ⟨_,0,.stop _,by decide,by cases a <;> decide⟩
  | cons b xs ih =>
    cases a with
    | false =>
      obtain ⟨ys,k,h,hk,hy⟩ := ih b
      exact ⟨_,k,prefixZero h,by simp; omega,by simpa [ones] using hy⟩
    | true =>
      obtain ⟨ys,k,h,hk,hy⟩ := ih (!b)
      exact ⟨_,k+1,.step [] xs _ b k (prefixZero h),by simpa using hk,
        by simpa [ones] using hy⟩

theorem connected (a : Bool) (xs : List Bool) (odd : ones (a::xs) % 2 = 1) :
    ∃ ys k, Walk (a::xs) ys k ∧ k ≤ xs.length ∧ ones ys = 1 := by
  obtain ⟨ys,k,h,hk,hy⟩ := sweep a xs
  have := parity h
  exact ⟨ys,k,h,hk,by omega⟩

/-- With three positive cyclic gaps, summing over the three possible
forward hops reduces the gap product by the circumference in total.
A zero gap means absorption. Use integer arithmetic for the identity. -/
theorem drift (a b c : Int) :
    (a-1)*(b+1)*c + a*(b-1)*(c+1) + (a+1)*b*(c-1) =
    3*a*b*c - (a+b+c) := by
  grind

#print axioms connected
#print axioms drift
end Unification.Signalling.NeutralRepair
