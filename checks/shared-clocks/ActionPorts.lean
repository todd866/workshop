import ActionSteer

namespace ActionPorts
open Finset ActionTicks
variable {ι : Type} [Fintype ι] {m : ℕ} {z : ℂ}

noncomputable def dot (a b : ι → ℂ) :=
  ∑ i, starRingEnd ℂ (a i) * b i

noncomputable def move (z : ℂ) (k : ι → ℕ) (j : ℕ) (a : ι → ℂ) :=
  fun i => (z^(k i))^j * a i

-- The port's yes/no test distinguishes tick zero. It commutes with
-- outside evolution. The state itself need not factor across this cut.
structure Reads (m : ℕ) (z : ℂ) (v : ι → ℂ) (total outside : ι → ℕ)
    (P : (ι → ℂ) → (ι → ℂ)) : Prop where
  adjoint : ∀ x y, dot (P x) y = dot x (P y)
  commutes : ∀ j x, P (move z outside j x) = move z outside j (P x)
  yes : P v = v
  no : ∀ j < m, j ≠ 0 → P (move z total j v) = 0

omit [Fintype ι] in
theorem undoOutside (hz : IsPrimitiveRoot z m) (hm : 0 < m)
    (outside : ι → ℕ) (j : ℕ) (v : ι → ℂ)
    (h : move z outside j v = 0) : v = 0 := by
  funext i
  exact (mul_eq_zero.mp (congrFun h i : (z^(outside i))^j*v i = 0)).resolve_left
    (pow_ne_zero _ (pow_ne_zero _ (hz.ne_zero hm.ne')))

theorem spectral (hm : 0 < m) (hz : IsPrimitiveRoot z m)
    (v : ι → ℂ) (unit : ∑ i, Complex.normSq (v i) = 1)
    (total k outside : ι → ℕ) (split : ∀ i, total i = outside i + k i)
    (P : (ι → ℂ) → (ι → ℂ)) (test : Reads m z v total outside P) :
    Perfect m z (fun i => Complex.normSq (v i)) k := by
  intro j hj
  by_cases he : j = 0
  · subst j
    simpa using congrArg Complex.ofReal unit
  have dec : move z total j v = move z outside j (move z k j v) := by
    funext i
    simp only [move, split i, pow_add, mul_pow, mul_assoc]
  have t := test.no j hj he
  rw [dec, test.commutes] at t
  have e := test.adjoint v (move z k j v)
  rw [test.yes, undoOutside hz hm _ _ _ t] at e
  simp only [he, ite_false]
  have zero : dot v (move z k j v) = 0 := by simpa [dot] using e
  rw [← zero]
  apply sum_congr rfl
  intro i _
  have reduce : z^(k i % m) = z^(k i) := by
    conv_rhs => rw [← Nat.mod_add_div (k i) m, pow_add, pow_mul, hz.pow_eq_one]
    simp
  rw [reduce, Complex.normSq_eq_conj_mul_self]
  unfold move
  ring

variable {g : ℕ}
noncomputable def charge (v : ι → ℂ) (k : ι → ℕ) :=
  2*∑ i, Complex.normSq (v i) * (k i:ℝ)

theorem spectralBill (hm : 0 < m) (hz : IsPrimitiveRoot z m)
    (v : ι → ℂ) (total : ι → ℕ) (k : Fin g → ι → ℕ)
    (ok : ∀ a, Perfect m z (fun i => Complex.normSq (v i)) (k a))
    (d : ℕ) (overlap : ∀ i, ∑ a, k a i ≤ d*total i) :
    (g:ℝ)*(m-1:ℝ) ≤ d*charge v total := by
  have single (a : Fin g) : (m:ℝ)-1 ≤ charge v (k a) :=
    lower hm hz _ _ (fun i => Complex.normSq_nonneg _) (ok a)
  have h := sum_le_sum (s := univ) (fun a _ => single a)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, charge, ← mul_sum] at h
  apply h.trans
  rw [charge, sum_comm, mul_left_comm (d:ℝ) 2]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_sum, mul_left_comm (d:ℝ)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast overlap i) (Complex.normSq_nonneg _)

theorem bill (hm : 0 < m) (hz : IsPrimitiveRoot z m)
    (v : ι → ℂ) (unit : ∑ i, Complex.normSq (v i) = 1)
    (total : ι → ℕ) (k outside : Fin g → ι → ℕ)
    (split : ∀ a i, total i = outside a i + k a i)
    (P : Fin g → (ι → ℂ) → (ι → ℂ)) (test : ∀ a, Reads m z v total (outside a) (P a))
    (d : ℕ) (overlap : ∀ i, ∑ a, k a i ≤ d*total i) :
    (g:ℝ)*(m-1:ℝ) ≤ d*charge v total := by
  exact spectralBill hm hz v total k (fun a =>
    spectral hm hz v unit total (k a) (outside a) (split a) (P a) (test a)) d overlap

theorem bits (n m d W C B : ℝ) (hn : 0 ≤ n) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (work : n ≤ 2*m*W) (clocks : n*(m-1) ≤ d*C) (budget : W+C ≤ B) :
    n ≤ 2*d*B := by
  refine ActionSteer.fanout n m d (n/d) W B hn hm hd ?_ work ?_
  · rw [mul_div_cancel₀ _ (by linarith : d ≠ 0)]
  · have h : n/d*(m-1) ≤ C := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < d), mul_comm C]
      exact clocks
    linarith

-- The first column of the real reflection at axis a is
-- (cos(2a), sin(2a)); its second is (sin(2a), -cos(2a)).
-- Two inner product constraints of one fixed isometric processor.
theorem programs (a b : ℝ) (q r : ℂ)
    (diag : q = ((Real.cos (2*a)*Real.cos (2*b)+Real.sin (2*a)*Real.sin (2*b):ℝ):ℂ)*r)
    (off : 0 = ((Real.cos (2*a)*Real.sin (2*b)-Real.sin (2*a)*Real.cos (2*b):ℝ):ℂ)*r)
    (sep : 0 < 2*b-2*a) (lim : 2*b-2*a < Real.pi) : q = 0 := by
  have nz : Real.cos (2*a)*Real.sin (2*b)-Real.sin (2*a)*Real.cos (2*b) ≠ 0 := by
    have e := Real.sin_pos_of_pos_of_lt_pi sep lim
    rw [Real.sin_sub] at e
    linarith
  have t := (mul_eq_zero.mp off.symm).resolve_left (by exact_mod_cast nz)
  rw [diag, t, mul_zero]

theorem gateSpectrum (hm : 0 < m) (hz : IsPrimitiveRoot z m)
    (v : ι → ℂ) (unit : ∑ i, Complex.normSq (v i) = 1)
    (k : ι → ℕ) (r : ℕ → ℂ) (a : ℕ → ℝ)
    (axes : ∀ j < m, 2*a j - 2*a 0 = j*Real.pi/m)
    (diag : ∀ j < m, dot v (move z k j v) =
      ((Real.cos (2*a 0)*Real.cos (2*a j)+Real.sin (2*a 0)*Real.sin (2*a j):ℝ):ℂ)*r j)
    (off : ∀ j < m, 0 = ((Real.cos (2*a 0)*Real.sin (2*a j)-
      Real.sin (2*a 0)*Real.cos (2*a j):ℝ):ℂ)*r j) :
    Perfect m z (fun i => Complex.normSq (v i)) k := by
  intro j hj
  by_cases he : j = 0
  · subst j
    simpa using congrArg Complex.ofReal unit
  have zero := programs _ _ _ _ (diag j hj) (off j hj)
    (by rw [axes j hj]; positivity)
    (by
      rw [axes j hj, div_lt_iff₀ (by positivity : (0:ℝ) < m), mul_comm Real.pi]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hj) Real.pi_pos)
  simp only [he, ite_false]
  rw [← zero]
  apply sum_congr rfl
  intro i _
  have reduce : z^(k i % m) = z^(k i) := by
    conv_rhs => rw [← Nat.mod_add_div (k i) m, pow_add, pow_mul, hz.pow_eq_one]
    simp
  rw [reduce, Complex.normSq_eq_conj_mul_self]
  unfold move
  ring

-- Restricted to the intended input trajectory, one fixed angular increment
-- agrees with every scheduled reflection. This does not implement the gates.
theorem trajectory (d : ℝ) (j : ℕ) :
    ActionSteer.path d 0 (j+1) = ActionSteer.path d 0 j + d := by
  rw [ActionSteer.route, ActionSteer.route, Nat.cast_succ]
  ring

theorem shell {R N M U : ℝ} (s : ActionShell.Shell R N M U)
    (f w h d B n m W C : ℝ) (hr : R = 3*M) (fast : w*R = N)
    (hd : 1 ≤ d) (hh : 0 < h) (hw : 0 < w) (hn : 0 ≤ n) (hm : 1 ≤ m)
    (work : n ≤ 2*m*W) (clocks : n*(m-1) ≤ d*C) (sum : W+C ≤ B)
    (budget : Real.pi*h*w*B ≤ f*M) :
    Real.pi*h*n ≤ 2*d*f*N*R^2 :=
  ActionSteer.shell s f w h d B n hr fast (by linarith) hh hw
    (bits n m d W C B hn hm hd work clocks sum) budget

-- Fourier phase on two energy registers. The reduced row overlap before
-- normalisation is diagonal, independently of the external time label.
theorem hidden (hm : 0 < m) (hz : IsPrimitiveRoot z m) (a b j : ℕ)
    (ha : a < m) (hb : b < m) :
    (∑ c ∈ range m, (z^(a*c+j*(a+c))) / (z^(b*c+j*(b+c)))) =
      if a = b then (m:ℂ) else 0 := by
  have hn := hz.ne_zero hm.ne'
  have e : ∀ c : ℕ, z^(a*c+j*(a+c)) / z^(b*c+j*(b+c)) =
      (z^(j*a)/z^(j*b)) * (z^a/z^b)^c := by
    intro c
    simp only [mul_add, pow_add, div_pow, ← pow_mul]
    field_simp
  simp_rw [e, ← mul_sum]
  rw [kernel hm hz a b ha hb]
  split
  · next h => rw [h, div_self (pow_ne_zero _ hn), one_mul]
  · rw [mul_zero]
end ActionPorts
