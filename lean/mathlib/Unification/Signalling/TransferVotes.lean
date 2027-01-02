import Unification.Signalling.TransferAnonymous

namespace Unification.Signalling.TransferVotes

/-- Signed public continuation estimate minus exit value. -/
def accepts (ties : Bool) (margin : Int) : Prop :=
  0 < margin ∨ (ties = true ∧ margin = 0)

def compatible (ties : Bool) (history : List Int) : Prop :=
  ∀ m ∈ history, accepts ties m

theorem weak_compatible {t : Bool} {h : List Int} (hc : compatible t h) :
    compatible true h := by
  intro m hm
  rcases hc m hm with hp | ⟨_, hz⟩
  · exact Or.inl hp
  · exact Or.inr ⟨rfl, hz⟩

/-- Among successful renewals only a tie can identify the rule. -/
theorem identifies {t : Bool} {h : List Int} (hc : compatible t h) :
    (∀ s, compatible s h → s = t) ↔ 0 ∈ h := by
  constructor
  · intro unique
    have ht := unique true (weak_compatible hc)
    apply Classical.byContradiction
    intro hn
    have hf : compatible false h := by
      intro m hm
      rcases hc m hm with hp | ⟨_, hz⟩
      · exact Or.inl hp
      · subst m
        exact False.elim (hn hm)
    have := unique false hf
    simp_all
  · intro hz s hs
    have a := hs 0 hz
    have b := hc 0 hz
    simp [accepts] at a b
    exact a.trans b.symm

theorem surviving_tie (a b m : Int) (h : m ≤ max a b)
    (u v : Bool) (hu : accepts u (m-a)) (hv : accepts v (m-b)) :
    (m = a ∧ u = true) ∨ (m = b ∧ v = true) := by
  unfold accepts at hu hv
  rcases hu with ha | ⟨ha,hz⟩
  · rcases hv with hb | ⟨hb,hz⟩
    · omega
    · exact Or.inr ⟨by omega,hb⟩
  · exact Or.inl ⟨by omega,ha⟩

end Unification.Signalling.TransferVotes
