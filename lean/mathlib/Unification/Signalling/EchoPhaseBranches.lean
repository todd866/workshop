import Unification.Signalling.EchoPhaseChoice

/-! Certificate for the three stationary regions under symmetric editing. -/
namespace Unification.Signalling.EchoPhaseBranches
open EchoThreeWay EchoPhaseChoice Lean.Grind Std

def million : Int := 16 * 524288 * 1000000
def best : Int := base + 3 * value false 9

def edits (i : Nat) : List Nat :=
  ([1,2,4,8,16] : List Nat).map (fun k => i ^^^ k) ++
  [i%32 + 32*((i/32+1)%3), i%32 + 32*((i/32+2)%3)]

def core : List Nat := [9,10,21,85]

theorem contacts :
    core.map (fun i => (edits i).filter (fun j => core.contains j)) =
      [[],[],[85],[21]] ∧
    core.map (fun i => (edits i).filter (fun j => 32 ≤ j && j < 64)) =
      [[41],[42],[53],[53]] := by decide

set_option maxHeartbeats 4000000 in
theorem menu_bounds :
    (List.range 32).all (fun i => [false,true].all fun s =>
      let f := base + 3*value s i
      decide (999*best ≤ 1000*(f-fee) ∧ 1000*f ≤ 1001*best ∧
        (i ≠ 9 → i ≠ 10 → i ≠ 21 → f+810*million ≤ best))) = true ∧
    best < 53000000*million ∧
    1857*2*million + million/250 ≤ span-2*edge ∧
    span-2*edge + million/250 ≤ 1859*2*million := by decide

-- The aggregate balance splits from the two aggregate fixed-point equations.
theorem split {R : Type} [CommRing R] (p b y l f g i j : R)
    (h : l*(b+y) = b*g+y*f+p*(i+j))
    (k : b*(y*(f-g)+p*i) = y*p*j) :
    (b+y)*(l*y-y*f-p*i) = 0 := by grind

-- Shares in thousandths, contributions in units of B/10^6.
def lowerFace (m : Nat) : Bool :=
  let b := 1000-m
  decide (b*(999*(m-520)*1000) >
    b*520*(2080*b+690*m+30000) + 520*1010*1000)

def upperFace (m y a : Nat) : Bool :=
  let b := 1000-m
  decide (1001*(a+1)*1000 + y*20000 < y*(2050*b+660*m))

theorem face_bounds :
    lowerFace 950 = true ∧ lowerFace 970 = true ∧
    upperFace 800 510 290 = true ∧
    1001*2*1000 + 5*20000 < 5*2050*994 ∧
    7*53000000*2001 < 809*1000000000 ∧
    100*1857*999*2000 > 205*901*1000*2001 := by decide

end Unification.Signalling.EchoPhaseBranches
