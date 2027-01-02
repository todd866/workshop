import ActionLapse

namespace ActionRadar
open Finset ActionLapse
open scoped ComplexConjugate

noncomputable def wave (t : ℝ) (m : ℕ) : ℂ :=
  Complex.exp (Complex.I * (t:ℂ) * m)

theorem fixed (z j m R : ℕ) (h : z+j+m = R) (t : ℝ) :
    wave t z * wave t j * wave t m = wave t R := by
  unfold wave
  rw [← Complex.exp_add, ← Complex.exp_add, ← h]
  push_cast
  ring_nf

theorem phase (q m : ℕ) (t : ℝ) :
    wave t m * conj (wave t (m+q)) = wave (-t) q := by
  unfold wave
  rw [← Complex.exp_conj, ← Complex.exp_add]
  push_cast
  simp only [map_mul, map_add, Complex.conj_I, Complex.conj_ofReal, map_natCast]
  congr 1
  ring

variable {A : Type} [Fintype A]

-- w s counts the occupied branch completions for other-site string s.
-- The unoccupied branch has w s + q completions, including every occupied j.
theorem cross (w : A → ℕ) (q : ℕ) (t : ℝ) :
    (∑ s, ∑ j ∈ range (w s),
      wave t (w s-1-j) * conj (wave t (w s-1-j+q))) =
    ((∑ s, w s : ℕ) : ℂ) * wave (-t) q := by
  simp only [phase, sum_const, card_range, nsmul_eq_mul, Nat.cast_sum, sum_mul]

theorem totals (w : A → ℕ) (q : ℕ) :
    ∑ s, (w s+q) = (∑ s, w s) + Fintype.card A*q := by
  simp [sum_add_distrib]

theorem visibility (a b : ℝ) (h : 0 < a+b) :
    2*(b/(a+b)) = 1-(a-b)/(a+b) := by
  field_simp
  ring

theorem localClock (b : ℝ) (hb : 0 ≤ b) :
    Real.sqrt (2*single b-1) + 2*((1-b)/2) = 1 := by
  rw [recover _ hb]
  ring

theorem parity (j r : ℕ) :
    (-1:ℂ)^(j*(r+1)) * (-1:ℂ)^(j*r) = (-1:ℂ)^j ∧
    (-1:ℂ)^(j*(r+2)) * (-1:ℂ)^(j*r) = 1 := by
  rw [← pow_add, ← pow_add, show j*(r+1)+j*r = 2*(j*r)+j by ring,
    show j*(r+2)+j*r = 2*(j*r+j) by ring, pow_add, pow_mul, pow_mul]
  norm_num

theorem alternating (n : ℕ) : ∑ j ∈ range (2*n), (-1:ℂ)^j = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, pow_succ]
    ring

theorem hidden (w : A → ℕ) (q : ℕ) (t : ℝ) :
    (∑ s, ∑ j ∈ range (2*w s),
      (-1:ℂ)^j * (wave t (2*w s-1-j) * conj (wave t (2*w s-1-j+q)))) = 0 := by
  simp only [phase, ← sum_mul, alternating, zero_mul, sum_const_zero]

theorem recoverThree (a b c : ℝ) :
    ((a+b)+(a+c)-(b+c))/2 = a := by ring

theorem pairAmbiguity (a b ε : ℝ) :
    (a+ε)+(b-ε) = a+b := by ring

-- A calibrated static observer measures elapsed proper time N times
-- the coordinate round trip. Divide by 2N to recover optical range.
theorem echo (B d : ℝ) (hb : 0 < B) : B*(2*d)/(2*B) = d := by
  field_simp

-- In the optical chart with Y=1/N, scalar curvature is 2(YY''-Y'^2).
noncomputable def scalar (Y : ℝ → ℝ) (x : ℝ) :=
  2*(Y x * deriv (deriv Y) x - (deriv Y x)^2)

theorem opticalFlat (k x : ℝ) : scalar (fun t => Real.exp (k*t)) x = 0 := by
  have h (t : ℝ) : HasDerivAt (fun u => Real.exp (k*u)) (Real.exp (k*t)*k) t := by
    simpa using ((hasDerivAt_id' t).const_mul k).exp
  unfold scalar
  rw [show deriv (fun t => Real.exp (k*t)) = (fun t => Real.exp (k*t)*k)
    from funext (fun t => (h t).deriv), ((h x).mul_const k).deriv]
  ring

theorem opticalAdS (a b x : ℝ) : scalar (fun t => a+b*t) x = -2*b^2 := by
  have h (t : ℝ) : HasDerivAt (fun u => a+b*u) b t := by
    simpa using (((hasDerivAt_id' t).const_mul b).const_add a)
  unfold scalar
  rw [show deriv (fun t => a+b*t) = (fun _ => b) from funext (fun t => (h t).deriv)]
  simp

theorem samples (x : ℝ) :
    Real.exp (-(Real.log 2)*x) = 1/Real.exp (Real.log 2*x) := by
  rw [neg_mul, Real.exp_neg, one_div]

theorem adSdelay (k : ℝ) (hk : 0 < k) :
    (Real.exp (k*1)-1)/k = 2*((1-Real.exp (k*(-1)))/k) ↔ Real.exp k = 2 := by
  rw [mul_one, mul_neg_one, Real.exp_neg]
  have hp := Real.one_lt_exp_iff.mpr hk
  have h : 0 < Real.exp k := by positivity
  field_simp
end ActionRadar
