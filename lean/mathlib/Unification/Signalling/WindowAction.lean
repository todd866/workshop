import Unification.Signalling.RouteChoice

/-! A visitor must choose both a window and a sign before arrival.
The four targets (empty window, required sign) are equiprobable. -/
namespace Unification.Signalling.WindowAction
open ReaderCompetition

abbrev Command := Bool × Bool

def gross (L : Rat) (target out : Command) :=
  if target.2 = out.2 then (if target.1 = out.1 then 6 else L)
  else (if target.1 = out.1 then -6 else -L)

def total (f : Command → Rat) :=
  f (false,false) + f (false,true) + f (true,false) + f (true,true)

def bonus (L : Rat) (out target : Command) : Rat :=
  if target = out then 6-L else 0

theorem single (L : Rat) (out : Command) : total (bonus L out) = 6-L := by
  rcases out with ⟨a,b⟩
  cases a <;> cases b <;> simp [total, bonus] <;> grind

def cheap (L : Rat) := (6+L)/2-4

/-- Even a fully informed encoder can send only one of two commands. -/
theorem bound (L : Rat) (lo : 0 ≤ L) (hi : L ≤ 6)
    (enc : Command → Bool) (dec : Bool → Command) :
    total (fun t => gross L t (dec (enc t)))/4-4 ≤ cheap L := by
  have each (t : Command) :
      gross L t (dec (enc t)) ≤ L + bonus L (dec false) t + bonus L (dec true) t := by
    cases enc t <;> simp only [gross, bonus, Prod.ext_iff] <;> grind
  have a := each (false,false)
  have b := each (false,true)
  have c := each (true,false)
  have d := each (true,true)
  have u := single L (dec false)
  have v := single L (dec true)
  unfold total at u v ⊢
  unfold cheap
  grind

theorem attain (L : Rat) :
    total (fun t => gross L t (false,t.2))/4-4 = cheap L := by
  simp [total,gross,cheap]
  grind

/-- Per-pattern weights indexed by the number of active competitors.
Every unobserved bit has exactly two completions. -/
def mass (even : Bool) (k : Nat) : Rat :=
  (if k=3 then 9/100 else 0) + (if (k%2 == 0) = even then 2/25 else 0)

theorem hidden (k : Nat) (h : k < 4) :
    mass true k + mass true (k+1) = mass false k + mass false (k+1) := by
  have : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases this with h|h|h|h <;> subst k <;> decide +kernel

def busy (e : Bool) :=
  6*mass e 0 + 4*3*mass e 1 + 6*2*mass e 2 + 4*(6/4)*mass e 3 + (6/5)*mass e 4

theorem normalized (e : Bool) :
    mass e 0 + 4*mass e 1 + 6*mass e 2 + 4*mass e 3 + mass e 4 = 1 := by
  cases e <;> decide +kernel

theorem crossing (p : Rat) :
    gain steady 0 < cheap ((1-p)*busy false+p*busy true) ↔
      375/14276 + 1/100 < (6/125)*p := by
  have a : busy false = 99/50 := by decide +kernel
  have b : busy true = 519/250 := by decide +kernel
  rw [a,b,stationary.2.2]
  unfold cheap
  grind

theorem reversal :
    busy false = 99/50 ∧ busy true = 519/250 ∧
    cheap (busy false) < 0 ∧ 0 < gain steady 0 ∧
    gain steady 0 < cheap (busy true) := by decide +kernel

end Unification.Signalling.WindowAction
