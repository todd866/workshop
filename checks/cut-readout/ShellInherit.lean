import Mathlib

namespace ShellInherit

/-- Unnormalised masses divided each round by the best raw rate.
    X is the winning size indexed by persistence step and generation.
    B is everything except that size at persistence one. -/
structure Contest (X : ℕ → ℕ → ℝ) (B : ℕ → ℝ) : Prop where
  start : X 0 0 = 1
  pool : B 0 ≤ 12
  positive : ∀ t, 0 ≤ X 10 t
  step : ∀ i < 10, X i i / 1000000 ≤ X (i+1) (i+1)
  retain : ∀ t, 99/100 * X 10 t ≤ X 10 (t+1)
  leak : ∀ t, B (t+1) ≤ 3/4 * B t + X 10 t / 100

variable {X : ℕ → ℕ → ℝ} {B : ℕ → ℝ}

theorem found (c : Contest X B) (i : ℕ) (h : i ≤ 10) :
    (1/1000000:ℝ)^i ≤ X i i := by
  induction i with
  | zero => simp [c.start]
  | succ i ih =>
    rw [pow_succ]
    exact le_trans (by linarith [ih (by omega)]) (c.step i h)

theorem persist (c : Contest X B) (n : ℕ) :
    (1/1000000:ℝ)^10 * (99/100)^n ≤ X 10 (10+n) := by
  induction n with
  | zero => simpa using found c 10 le_rfl
  | succ n ih =>
    rw [pow_succ (99/100:ℝ)]
    exact le_trans (by linarith) (c.retain (10+n))

theorem excess (c : Contest X B) (t : ℕ) :
    B t ≤ X 10 t / 24 + 12 * (3/4)^t := by
  induction t with
  | zero => rw [pow_zero]; linarith [c.pool,c.positive 0]
  | succ t ih =>
    rw [pow_succ]
    linarith [c.leak t,c.retain t]

theorem margin (n : ℕ) (hn : 600 ≤ n) :
    12 * (3/4:ℝ)^(10+n) < (1/1000000:ℝ)^10 * (99/100)^n / 1000 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [pow_add, show 600 = 100*6 by decide, pow_mul, pow_mul]
    norm_num
  | succ n _ ih =>
    rw [show 10+(n+1) = (10+n)+1 by omega,pow_succ,pow_succ (99/100:ℝ)]
    linarith [show 0 < (3/4:ℝ)^(10+n) by positivity]

theorem takeover (c : Contest X B) (t : ℕ) (ht : 610 ≤ t) :
    95/100 * (X 10 t + B t) < X 10 t := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 10 ≤ t by omega)
  linarith [excess c (10+n),persist c n,margin n (by omega),c.positive (10+n)]

/-- The same common normalization cancels from all shares. -/
theorem normalize (a b z : ℝ) (hz : 0 < z) :
    (a/z)/(a/z+b/z) = a/(a+b) := by
  rw [← add_div,div_div_div_cancel_right₀ hz.ne']

/-- A path with j repeats can accommodate any r of those repeats as
    forced reuses. The binomial expansion gives the path numerator. -/
theorem decompose (j m : ℕ) (p : ℝ) :
    (1+((m:ℝ)-1)*p)^j =
      ∑ r ∈ Finset.range (j+1), ((m:ℝ)*p)^r * (1-p)^(j-r) * (j.choose r:ℝ) := by
  rw [show 1+((m:ℝ)-1)*p = (m:ℝ)*p + (1-p) by ring,add_pow]


end ShellInherit
