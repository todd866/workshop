import Unification.Signalling.EchoMoments

/-! What a unique periodic response implies for matched observations. -/
namespace Unification.Signalling.EchoSymmetry
open Lean.Grind Std

-- F and G advance through the two halves. J swaps their roles.
theorem half_turn {X : Type} (F G J : X → X)
    (inv : ∀ x, J (J x) = x) (swap : ∀ x, G (J x) = J (F x))
    (x : X) (cycle : G (F x) = x) (unique : ∀ y, G (F y) = y → y = x) :
    F x = J x := by
  have h : F (J (F x)) = J x := by
    have k := swap (J (F x))
    rw [inv, cycle] at k
    exact (inv _).symm.trans (congrArg J k.symm)
  have fix := unique (J (F x)) (by rw [h, swap])
  exact (inv _).symm.trans (congrArg J fix)

theorem matching {X Y : Type} (F G J : X → X) (on off : X → Y)
    (inv : ∀ x, J (J x) = x) (swap : ∀ x, G (J x) = J (F x))
    (reader : ∀ z, off (J z) = on z) (x : X)
    (cycle : G (F x) = x) (unique : ∀ y, G (F y) = y → y = x) :
    off (F x) = on x := by
  rw [half_turn F G J inv swap x cycle unique, reader]

-- Any joint function of invariant local features inherits their symmetry.
theorem population {I X Y Z : Type} (J : X → X) (v : I → X → Y)
    (even : ∀ i x, v i (J x) = v i x) (read : (I → Y) → Z) (x : X) :
    read (fun i => v i (J x)) = read (fun i => v i x) :=
  congrArg read (funext fun i => even i x)

theorem centred {R : Type} [CommRing R] (a b t h m k : R) :
    2*(b+m*t+k)-(a+m*(t-h)+k)-(a+m*(t+h)+k) = 2*(b-a) := by grind

-- Each cycle has a partner with the reverse observation contrast.
theorem paired {X R : Type} [CommRing R] (F G J : X → X) (on off : X → R)
    (inv : ∀ x, J (J x) = x) (swap : ∀ x, G (J x) = J (F x))
    (reader : ∀ z, off (J z) = on z) (x : X) (cycle : G (F x) = x) :
    let y := J (F x)
    G (F y) = y ∧ off (F y) - on y = -(off (F x) - on x) := by
  have k := swap (J (F x))
  rw [inv, cycle] at k
  have h : F (J (F x)) = J x := (inv _).symm.trans (congrArg J k.symm)
  have r := reader (J (F x))
  rw [inv] at r
  dsimp
  rw [h, swap, reader, r]
  grind

-- Distinct cycles can exchange under symmetry and retain an odd component.
theorem nonunique :
    let F := fun b : Bool => b
    let G := fun b : Bool => b
    let J := Bool.not
    (∀ b, G (J b) = J (F b)) ∧ G (F true) = true ∧ F true ≠ J true := by
  decide

end Unification.Signalling.EchoSymmetry
