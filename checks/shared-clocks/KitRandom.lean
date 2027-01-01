import Mathlib

namespace KitRandom

-- 0,1,2 represent incoming, empty, outgoing.
abbrev State := Fin 3 × Fin 3 × Fin 3
def rot (s : State) : State := (s.2.1,s.2.2,s.1)
def bias : State → ℤ
  | (0, 0, 0) => -39
  | (0, 0, 1) => -25
  | (0, 0, 2) => -25
  | (0, 1, 0) => -25
  | (0, 1, 1) => -12
  | (0, 1, 2) => -15
  | (0, 2, 0) => -25
  | (0, 2, 1) => -21
  | (0, 2, 2) => -25
  | (1, 0, 0) => -25
  | (1, 0, 1) => -12
  | (1, 0, 2) => -21
  | (1, 1, 0) => -12
  | (1, 1, 1) => 0
  | (1, 1, 2) => -12
  | (1, 2, 0) => -15
  | (1, 2, 1) => -12
  | (1, 2, 2) => -25
  | (2, 0, 0) => -25
  | (2, 0, 1) => -15
  | (2, 0, 2) => -25
  | (2, 1, 0) => -21
  | (2, 1, 1) => -12
  | (2, 1, 2) => -25
  | (2, 2, 0) => -25
  | (2, 2, 1) => -25
  | (2, 2, 2) => -39

def tailOK (s : State) : Bool := s.1 != 2
def headOK (s : State) : Bool := s.2.1 != 0
def full (s : State) := tailOK s && headOK s

-- Illegal requests to a full slot are simply discarded.
def score (s : State) (a b : Bool) : ℤ :=
  let u := a && tailOK s
  let v := b && headOK s
  let y : State := (if u then s.1+1 else s.1, if v then s.2.1-1 else s.2.1, s.2.2)
  (if u && v then 33 else if u || v then 4 else 0) + bias y - bias s

def takeAll (s : State) := score s true true
abbrev balanced (s : State) := s.1.val + s.2.1.val + s.2.2.val = 3

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem rotate : ∀ s : State, bias (rot s) = bias s := by decide

theorem best : ∀ (s : State) (a b : Bool), score s a b ≤ takeAll s := by decide

theorem average : ∀ s : State,
    takeAll s + takeAll (rot s) + takeAll (rot (rot s)) = 54 := by decide

theorem paired : ∀ s : State, balanced s →
    score s (full s) (full s) = takeAll s := by decide

-- 3 times the change in completions plus the change in occupied slots.
def delta (x : Fin 3) (outgoing : Bool) : ℤ :=
  if x == 1 then 1 else if (x == 0) == outgoing then 2 else 0

theorem mean : ∀ x : Fin 3, delta x true + delta x false = 2 := by decide

def sq (x y : Fin 3) : ℤ :=
  (delta x true - delta y false)^2 + (delta x false)^2 + (delta y true)^2

theorem spread : ∀ x y : Fin 3,
    (x = 0 ∧ y = 2) ∨ 2 ≤ sq x y := by decide

theorem escape : sq 1 1 = 2 := by decide

theorem cheap (c : ℚ) :
    (1-29*c/25)*(4/3) + (29*c/25)*(18/29) = 4/3-62*c/75 := by ring

theorem dear (c : ℚ) :
    (2-c)/(2-25/29)*(18/29) = (6/11)*(2-c) := by ring

end KitRandom
