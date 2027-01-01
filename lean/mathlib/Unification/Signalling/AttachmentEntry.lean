import Unification.Signalling.SiblingDispersal

/-! Two independent fair movement choices separate unattached siblings
half the time. Any surviving tether overrides separation. Separated
siblings rematch among the separated members of their parity class. -/
namespace Unification.Signalling.AttachmentEntry

def leak (f : Rat) (n : Nat) := (1/2:Rat)*f^n

theorem another (f : Rat) (n : Nat) : leak f (n+1) = f*leak f n := by
  unfold leak
  rw [Rat.pow_succ]
  grind

/-- Rare contributors lose their transfer on separation. P is a
pooled offspring entry, T its gift part and c the per-link charge. -/
def rare (P T c f : Rat) (n : Nat) := P-leak f n*T-n*c

theorem increment (P T c f : Rat) (n : Nat) :
    rare P T c f (n+1)-rare P T c f n = leak f n*(1-f)*T-c := by
  unfold rare
  rw [another]
  simp only [Rat.natCast_add]
  grind

/-- p is the contributor fraction. a and b are separation probabilities
for contributors and noncontributors. q is the contributor fraction
among separated individuals, specified by mass balance. -/
theorem conserve (a b p q : Rat)
    (balance : (p*a+(1-p)*b)*q=p*a) :
    p*(1-a+a*q)+(1-p)*b*q = p := by grind

/-- If contributors sometimes split, then a vanishing population of
unattached noncontributors meets contributors upon rematching. -/
theorem endpoints (a b : Rat) (ha : 0 < a) (hb : 0 < b) :
    (0*a+(1-0)*b)*0 = 0*a ∧ (1*a+(1-1)*b)*1 = 1*a ∧
    (∀ q : Rat, b*q = 0 → q = 0) ∧ (∀ q : Rat, a*q = a → q = 1) := by
  refine ⟨by grind, by grind, ?_, ?_⟩
  · intro q h
    grind
  · intro q h
    grind

/-- At equal frequencies in the rematching pool, the population
fraction of noncontributors need only be a/(a+b). -/
theorem half (a b p : Rat) (h : (a+b)*(1-p)=a) :
    (p*a+(1-p)*b)*(1/2)=p*a := by grind

#print axioms increment
#print axioms conserve
#print axioms endpoints
#print axioms half
end Unification.Signalling.AttachmentEntry
