import Unification.Signalling.EchoWitness

/-! Retaining local reports between generations. One fresh two-exchange
record per current reader. No independence between readers is required. -/
namespace Unification.Signalling.EchoReportWindow

-- The most recent observation starts a new window or extends a silent run.
def quiet (seen : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | _+1, 0 => !seen 0
  | n+1, t+1 => (!seen (t+1)) && quiet seen n t

theorem silent_step (seen : Nat → Bool) (n t : Nat) :
    quiet seen (n+1) (t+1) = true ↔
      seen (t+1) = false ∧ quiet seen n t = true := by
  simp [quiet]

-- Every restrictive decision has a report among its last n inputs.
theorem recent (seen : Nat → Bool) (n t : Nat)
    (h : quiet seen n t = false) :
    ∃ s, s ≤ t ∧ t < s+n ∧ seen s = true := by
  induction n generalizing t with
  | zero => simp [quiet] at h
  | succ n ih =>
    cases t with
    | zero =>
      simp [quiet] at h
      exact ⟨0, by omega, by omega, h⟩
    | succ t =>
      cases e : seen (t+1) with
      | true => exact ⟨t+1, by omega, by omega, e⟩
      | false =>
        simp [quiet, e] at h
        obtain ⟨s, h1, h2, h3⟩ := ih t h
        exact ⟨s, by omega, by omega, h3⟩

-- D and F are time-averaged expected counts in millionths, with
-- a common positive denominator z. F counts only silent windows.
theorem seven (d f1 f2 f3 f4 f5 f6 f7 z : Int)
    (h1 : 1000*f1 ≤ 406*d)
    (h2 : 1000*f2 ≤ 399*f1+43000*z)
    (h3 : 1000*f3 ≤ 399*f2+43000*z)
    (h4 : 1000*f4 ≤ 399*f3+43000*z)
    (h5 : 1000*f5 ≤ 399*f4+43000*z)
    (h6 : 1000*f6 ≤ 399*f5+43000*z)
    (h7 : 1000*f7 ≤ 399*f6+43000*z) :
    1000000000000000000000*f7 ≤
      406*399^6*d + 43000000*(1000^5+399*1000^4+399^2*1000^3+
        399^3*1000^2+399^4*1000+399^5)*z := by
  omega

theorem abundance (d f z : Int) (hz : 0 < z)
    (miss : 1000000000000000000000*f ≤
      406*399^6*d + 43000000*(1000^5+399*1000^4+399^2*1000^3+
        399^3*1000^2+399^4*1000+399^5)*z)
    (drift : 154700000*z + 66500*(d-f) ≤ 100437*d) :
    4400*z < d := by omega

end Unification.Signalling.EchoReportWindow
