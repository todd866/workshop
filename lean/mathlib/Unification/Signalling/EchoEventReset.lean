import Unification.Signalling.EchoSharedBit

/-! Conditional overwrite in a stationary exchange. Costs use a common integer
scale. The finite stationary minima are calculated separately. -/
namespace Unification.Signalling.EchoEventReset

def update (flag phase : Bool) : Bool := if flag then false else phase

theorem blankRun (x a b : Bool) :
    update false (update false (x ^^ a) ^^ b) = x ^^ (a ^^ b) := by
  cases x <;> cases a <;> cases b <;> decide

theorem erase (x y : Bool) : update true x = update true y := rfl

-- Any binary write at a fixed event either collapses both inputs or permutes them.
theorem dichotomy (f : Bool → Bool) :
    (∀ x, f x = f false) ∨ (∀ x, f (f x) = x) := by
  cases h : f false <;> cases g : f true
  · left; intro x; cases x <;> simp [h,g]
  · right; intro x; cases x <;> simp [h,g]
  · right; intro x; cases x <;> simp [h,g]
  · left; intro x; cases x <;> simp [h,g]

-- Four times the loss. a,b,c,d are the class minima before charges.
theorem selective (a b c d p : Nat) :
    (b+p ≤ a ∧ b+p ≤ c+3*p ∧ b+p ≤ d+4*p) ↔
    (p+b ≤ a ∧ b ≤ c+2*p ∧ b ≤ d+3*p) := by omega

-- If selective reset already beats both more frequent writes at zero
-- price, only the reversible class can displace it.
theorem switch (a b c d p : Nat) (hc : b < c) (hd : b < d) :
    min (min a (b+p)) (min (c+3*p) (d+4*p)) = min a (b+p) := by omega

-- At complete mixing all four slopes may meet. Partial writes never
-- strictly beat both extremes when the intercepts are equally spaced.
theorem collinear (a b c d p s : Nat)
    (ha : a = d+4*s) (hb : b = d+3*s) (hc : c = d+s) :
    min a (d+4*p) ≤ b+p ∧ min a (d+4*p) ≤ c+3*p := by omega

-- q = 13/32. Conditional on the four exact stationary minima in the
-- checker, clear denominators for price n/t with t positive.
theorem price_limit (n t : Nat) :
    let p := 13055520249156730880*n
    let loss := 95267868195091726336*t+p
    (loss ≤ 106012354366931852800*t ∧
     loss ≤ 105092561154617113600*t+3*p ∧
     loss ≤ 95373343462903975975*t+4*p) ↔
      51764341760*n ≤ 42601232553*t := by
  dsimp
  omega

end Unification.Signalling.EchoEventReset
