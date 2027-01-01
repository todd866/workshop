import Unification.Signalling.EchoBoundary

/-! Certifying the combined rule from a payer's own action. -/
namespace Unification.Signalling.EchoWitness
open EchoEventReset

def write (selective flag phase : Bool) : Bool :=
  if selective then update flag phase else !flag

def report (paid flag out : Bool) : Bool := paid && !flag && !out

theorem exact_event (paid selective flag phase : Bool) :
    report paid flag (write selective flag phase) =
      (paid && selective && !flag && !phase) := by
  cases paid <;> cases selective <;> cases flag <;> cases phase <;> decide

-- Every local test sound on the four types is bounded by the report
-- on feasible observations. A non-diagnostic paid write is a copy.
theorem maximal (test : Bool → Bool → Bool → Bool)
    (sound : ∀ p s f y, test p f (write s f y) = true → (p && s) = true)
    (p s f y : Bool) (h : test p f (write s f y) = true) :
    report p f (write s f y) = true := by
  have hs := sound p s f y h
  have paid : p = true := by cases p <;> simp_all
  subst p
  by_cases hc : write s f y = !f
  · rw [hc] at h
    have no := sound true false f y h
    contradiction
  · cases s <;> cases f <;> cases y <;> simp_all [write, update, report]

-- Same payment count and same unordered action counts. Which person
-- wrote the zero distinguishes the two pairs.
theorem pairing :
    report true false (write true false false) = true ∧
    report false false (write true false false) = false ∧
    report true false (write false false false) = false := by decide

-- A paid history is a list of flag and post-write bit pairs.
-- If every entry passes the feasibility test and no witness occurs,
-- the whole record is consistent with copying at every step.
theorem history (xs : List (Bool × Bool))
    (feasible : ∀ x ∈ xs, ∃ s y, x.2 = write s x.1 y)
    (quiet : ∀ x ∈ xs, report true x.1 x.2 = false) :
    xs.map Prod.snd = xs.map (fun x => !x.1) := by
  apply List.map_congr_left
  intro x hx
  obtain ⟨s,y,h⟩ := feasible x hx
  have q := quiet x hx
  rw [h] at q ⊢
  cases s <;> cases hf : x.1 <;> cases y <;> simp_all [write, update, report]

-- Scaled ideal surplus M and six-observation surplus G. If M/7 < G/6
-- then any longer budget with surplus at most M earns less per trial.
theorem longer (M G x n : Nat) (h : 6*M < 7*G)
    (upper : x ≤ M) (length : 7 ≤ n) : 6*x < n*G := by
  have le := Nat.mul_le_mul_right G length
  omega

end Unification.Signalling.EchoWitness
