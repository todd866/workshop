import Mathlib

namespace ClockTrial

-- The reachable readings after startup, in order 000 010 011 100 101 111.
abbrev View := Bool × Bool × Bool

def live (v : View) : Bool := match v with
  | (false,false,true) | (true,true,false) => false
  | _ => true

def two (v : View) : Bool := !(v.1 || v.2.1)
def three (v : View) : Bool := two v && !v.2.2

theorem agree : ∀ v : View, live v = true → two v = three v := by decide
theorem startup : two (false,false,true) = true ∧ three (false,false,true) = false := by
  decide

-- One input cannot distinguish the repeat witness from all safe readings.
theorem one_wire : ∀ f : Bool → Bool, f false = true →
    f (false,true,false).1 = true ∧ f (true,false,false).2.1 = true ∧
    f (true,false,false).2.2 = true := by
  intro f h
  exact ⟨h,h,h⟩

-- A visit to a matching word escapes the startup alarm with positive chance.
theorem escape (q : ℚ) (hi : q < 1) :
    0 < (1-q)/5^4 ∧ (1-q)/5^4 ≤ 1-q := by
  constructor <;> linarith

-- Mean delivered reward per arrival in the embedded uniform word chain.
def rate (g x b y : ℚ) (m : ℚ) : ℚ :=
  (m*x+(32-m)*y)/(m*g+(32-m)*b)

def meanRate (g x b y : ℚ) :=
  (rate g x b y 5 + 2*rate g x b y 10)/3

def first := meanRate 514 (1923/4) (115457/513) 192
def second := meanRate 2053 1923 (115361/417) (32832/139)

theorem uphill (c : ℚ) (lo : 0 < c) (hi : c < first - 99/112) :
    99/112 < first-c ∧ first-c < second-2*c ∧
    second-2*c < 15/16-3*c ∧ 15/16-3*c < 15/16-2*c := by
  norm_num [first,second,meanRate,rate] at *
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem witness : (1:ℚ)/500 < first - 99/112 := by
  norm_num [first,meanRate,rate]

end ClockTrial
