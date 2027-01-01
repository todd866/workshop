import Mathlib

namespace ClockPrivate

-- Fix the incoming cut bit. Encode the internal edges as vertex increments
-- after removing deterministic drift, leaving the final vertex out.
def encode (a : Bool) : List Bool → List Bool
  | [] => []
  | b :: t => xor a b :: encode b t

def decode (a : Bool) : List Bool → List Bool
  | [] => []
  | y :: t => xor a y :: decode (xor a y) t

theorem cancel (a b : Bool) : xor a (xor a b) = b := by decide +revert

theorem left (a : Bool) (t : List Bool) : decode a (encode a t) = t := by
  induction t generalizing a with
  | nil => rfl
  | cons b t ih => simp only [encode, decode, cancel, ih]

theorem right (a : Bool) (t : List Bool) : encode a (decode a t) = t := by
  induction t generalizing a with
  | nil => rfl
  | cons b t ih => simp only [encode, decode, cancel, ih]

theorem uniform (a : Bool) : Function.Bijective (encode a) :=
  ⟨Function.LeftInverse.injective (left a), Function.RightInverse.surjective (right a)⟩

theorem sameLength (a : Bool) (t : List Bool) : (encode a t).length = t.length := by
  induction t generalizing a with
  | nil => rfl
  | cons b t ih => simp [encode, ih]

def parity : List Bool → Bool
  | [] => false
  | b :: t => xor b (parity t)

-- The last increment closes the path. The outgoing cut bit can be
-- a different member of the same tape, already fixed in this identity.
theorem publicBit (a b : Bool) (t : List Bool) :
    parity (encode a t ++ [xor (t.foldl (fun _ z => z) a) b]) = xor a b := by
  induction t generalizing a with
  | nil => simp [encode, parity]
  | cons x t ih =>
    rw [encode, List.cons_append, List.foldl_cons, parity, ih]
    cases a <;> cases b <;> cases x <;> rfl

-- Each fixed address flip is its own inverse. Its selection probability
-- therefore also contributes the same weight to the reverse transition.
theorem flip (i : Fin 11) (x : Fin 11 → Bool) :
    let f := fun (y : Fin 11 → Bool) (j : Fin 11) => if j = i then !(y j) else y j
    f (f x) = x := by
  funext j
  by_cases h : j = i <;> simp [h]

end ClockPrivate
