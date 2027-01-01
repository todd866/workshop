import Unification.Signalling.EchoSampling

/-! Finite assembly via an exponential moment. The rows give minimum
fitness in quarter units and a weight in units of 10⁻²⁰. -/
namespace Unification.Signalling.EchoQuorum

def rows : List (Nat × Nat) := [
  (70368744177664, 11995655963),
  (70366744177664, 216863468343),
  (70366744177664, 216863468343),
  (70364744177664, 8345761601),
  (70365841755188, 422346634335),
  (70369608046323, 14786990608700),
  (70369608046323, 14786990608700),
  (70366834712368, 406685979081),
  (70366744177664, 0),
  (70349346086079, 2036418996),
  (70349346086079, 2036418996),
  (70351211595394, 0),
  (70367841755188, 11579516999),
  (70365841755188, 211173323276),
  (70365841755188, 211173323276),
  (70363841755188, 8068912220),
  (70368258448384, 438283567802),
  (70366258448384, 11857787789655),
  (70366258448384, 11857787789655),
  (70364258448384, 309860706163),
  (70367234712368, 25168759883925),
  (70383747074673, 1500000000000000),
  (70383747074673, 1500000000000000),
  (70363234712368, 20117753682758),
  (70366258448384, 8662595830),
  (70345746086079, 87292263270),
  (70345746086079, 87292263270),
  (70362258448384, 5254951595),
  (70369234712368, 482934642925),
  (70367234712368, 12584379941962),
  (70367234712368, 12584379941962),
  (70365234712368, 337562849516)]

def scale : Nat := 10^20

def weight (i : Nat) := (rows.getD i (0,0)).2

-- Twice scale squared times v - v²/2.
def lower (i : Nat) :=
  let a := weight i
  a * (2*scale - a)

-- Mutation sends 499995 parts to the parent and one to each neighbour.
-- D is the upper mean fitness in quarter units before the first hit.
def check (i : Nat) : Bool :=
  let f := (rows.getD i (0,0)).1
  let D := 70383747074673 - 4*320000000
  let sum := 499995*lower i + lower (i ^^^ 1) + lower (i ^^^ 2) +
    lower (i ^^^ 4) + lower (i ^^^ 8) + lower (i ^^^ 16)
  decide (weight i ≤ 1500000000000000 ∧
    D * (2*scale) * 500000 * (2000001*weight i + 2000000*50000) ≤
    2000000 * f * sum)

theorem certificate : rows.length = 32 ∧ (List.range 32).all check = true := by
  decide

-- Scaling down a nonnegative Laplace argument improves the quadratic bound.
open Lean.Grind Std
theorem scaling {R : Type} [CommRing R] (a v : R) :
    2*a*v-(a*v)^2 - a*(2*v-v^2) = a*(1-a)*v^2 := by grind

-- A full block of two million increments doubles the initial tilt.
theorem ramp (x : Nat → Int) (n : Nat) (pos : 0 ≤ x 0)
    (step : ∀ i < n, 2000001*x i ≤ 2000000*x (i+1)) :
    2000000*x 0 + (n : Int)*x 0 ≤ 2000000*x n ∧ x 0 ≤ x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun i hi => step i (by omega))
    have last := step n (by omega)
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

-- Integer checks for the exponential barrier on an excursion.
theorem inside : 125001*(2000000-15) ≥ 125000*2000000 := by decide
theorem entry : 61*9993*(2000000-15) ≥ 6095*100*2000000 := by decide

end Unification.Signalling.EchoQuorum
