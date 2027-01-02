import ActionPorts
namespace ActionJoint
open Finset Polynomial
variable {m g : ℕ} {ι : Type} [Fintype ι]
noncomputable def wheel (m : ℕ) : ℂ[X] := ∑ r ∈ range m, X^r
noncomputable def liftPower (m k : ℕ) : ℂ[X] :=
  C (m:ℂ)*(X^k-X^(k%m)) + wheel m

theorem rotor (m k : ℕ) : wheel m ∣ liftPower m k := by
  have h : wheel m ∣ X^m-1 := ⟨X-1,(geom_sum_mul X m).symm⟩
  have d : wheel m ∣ (X^m)^(k/m)-1 := by
    rw [← geom_sum_mul]
    exact dvd_mul_of_dvd_right h _
  apply dvd_add _ (dvd_refl _)
  apply dvd_mul_of_dvd_right
  convert dvd_mul_of_dvd_left d ((X:ℂ[X])^(k%m)) using 1
  rw [sub_mul, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod]

theorem degree (hm : 0 < m) : (wheel m).natDegree = m-1 := by
  have e : (wheel m).coeff (m-1) = 1 := by
    simp [wheel, coeff_X_pow, show m-1 < m by omega]
  apply le_antisymm
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    rw [natDegree_X_pow]
    exact Nat.le_sub_one_of_lt (mem_range.mp hi)
  · exact le_natDegree_of_ne_zero (by rw [e]; norm_num)

def Away (k : Fin g → ι → ℕ) (a : Fin g) {β : Type} (F : ι → β) :=
  ∀ i j, (∀ b, b ≠ a → k b i = k b j) → F i = F j

def Balanced (m : ℕ) (p : ι → ℂ) (k : Fin g → ι → ℕ) :=
  ∀ a (F : ι → ℂ[X]), Away k a F →
    ∑ i, C (p i)*F i*(C (m:ℂ)*X^(k a i%m)) =
    ∑ i, C (p i)*F i*wheel m

theorem divides (p : ι → ℂ) (k : Fin g → ι → ℕ) (h : Balanced m p k) :
    wheel m ^ g ∣ C (m:ℂ)^g * ∑ i, C (p i)*X^(∑ a, k a i) := by
  let val := fun (s : Finset (Fin g)) (a : Fin g) (i : ι) =>
    if a ∈ s then liftPower m (k a i) else C (m:ℂ)*X^(k a i)
  let poly := fun s => ∑ i, C (p i)*∏ a, val s a i
  have eq (s : Finset (Fin g)) : poly s = poly ∅ := by
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert a s ha ih =>
      rw [← ih]
      let F := fun i => ∏ b ∈ univ.erase a, val s b i
      have away : Away k a F := by
        intro i j hij
        apply prod_congr rfl
        intro b hb
        simp only [val, hij b (mem_erase.mp hb).1]
      have key (i : ι) : (∏ b, val (insert a s) b i) = F i * liftPower m (k a i) := by
        rw [← prod_erase_mul _ _ (mem_univ a)]
        congr 1
        · apply prod_congr rfl
          intro b hb
          simp [val,(mem_erase.mp hb).1]
        · simp [val]
      have old (i : ι) : (∏ b, val s b i) = F i*(C (m:ℂ)*X^(k a i)) := by
        rw [← prod_erase_mul _ _ (mem_univ a)]
        simp [val, F, ha]
      unfold poly
      simp_rw [key, old, ← mul_assoc (C (p _)) (F _)]
      have r := h a F away
      simp only [liftPower, mul_sub, mul_add, sum_add_distrib, sum_sub_distrib]
      rw [r, sub_add_cancel]
  have first : poly ∅ = C (m:ℂ)^g * ∑ i, C (p i)*X^(∑ a, k a i) := by
    unfold poly
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp [val, prod_mul_distrib, prod_pow_eq_pow_sum, mul_left_comm]
  rw [← first, ← eq univ]
  apply dvd_sum
  intro i _
  apply dvd_mul_of_dvd_right
  simpa [val] using prod_dvd_prod_of_dvd (s := (univ : Finset (Fin g)))
    (fun _ => wheel m) (fun a => liftPower m (k a i)) (fun _ _ => rotor _ _)

theorem trimmed (hm : 0 < m) (p : ι → ℂ)
    (k : Fin g → ι → ℕ) (h : Balanced m p k) (A : ℕ)
    (lo : ∀ i, A ≤ ∑ a, k a i) :
    wheel m ^ g ∣ C (m:ℂ)^g * (∑ i, C (p i)*X^((∑ a, k a i)-A)) := by
  let Q := ∑ i, C (p i)*X^((∑ a, k a i)-A)
  have cop : IsCoprime (wheel m) X := by
    refine ⟨1-X, X^(m-1), ?_⟩
    have e : wheel m*(X-1) = X^m-1 := geom_sum_mul _ _
    rw [← pow_succ, Nat.sub_add_cancel hm]
    linear_combination -e
  have t := divides p k h
  have e : (∑ i, C (p i)*X^(∑ a, k a i)) = X^A*Q := by
    unfold Q
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (lo i)]
  rw [e, mul_left_comm] at t
  have d := (show IsCoprime (wheel m ^ g) (X ^ A) from cop.pow_left.pow_right).dvd_of_dvd_mul_left t
  exact d

theorem width (hm : 0 < m) (p : ι → ℂ) (unit : ∑ i, p i = 1)
    (k : Fin g → ι → ℕ) (h : Balanced m p k) (A B : ℕ)
    (lo : ∀ i, A ≤ ∑ a, k a i) (hi : ∀ i, ∑ a, k a i ≤ B) :
    g*(m-1) ≤ B-A := by
  let Q := ∑ i, C (p i)*X^((∑ a, k a i)-A)
  have d := trimmed hm p k h A lo
  have ne : C (m:ℂ)^g*Q ≠ 0 := by
    have hq : eval 1 Q = 1 := by simp [Q,eval_finsetSum,unit]
    exact mul_ne_zero (pow_ne_zero _ (by simp [hm.ne'])) (by intro z; simp [z] at hq)
  have deg := natDegree_le_of_dvd d ne
  rw [natDegree_pow, degree hm] at deg
  apply deg.trans
  rw [← map_pow]
  apply (natDegree_mul_le).trans
  rw [natDegree_C, zero_add]
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_mul_le).trans
  rw [natDegree_C, zero_add, natDegree_X_pow]
  exact Nat.sub_le_sub_right (hi i) A

omit [Fintype ι] in
theorem relational (z : ℂ) (hz : z ≠ 0) (total ref : ι → ℕ) (Q j : ℕ)
    (fixed : ∀ i, total i + ref i = Q) (v : ι → ℂ) (i : ι) :
    z^(Q*j) * ((z^(ref i*j))⁻¹ * v i) = ActionPorts.move z total j v i := by
  unfold ActionPorts.move
  rw [← fixed i, add_mul, pow_add, pow_mul z (total i), mul_assoc,
    mul_inv_cancel_left₀ (pow_ne_zero _ hz)]

open ActionPorts
theorem weighted {z : ℂ} (hm : 0 < m) (hz : IsPrimitiveRoot z m)
    (w : ι → ℂ) (k : ι → ℕ)
    (h : ∀ j < m, j ≠ 0 → ∑ i, w i * (z^(k i%m))^j = 0)
    (b : ℕ) (hb : b < m) :
    ∑ i, w i * (if k i%m = b then (m:ℂ) else 0) = ∑ i, w i := by
  simp_rw [← ActionTicks.kernel hm hz _ b (Nat.mod_lt _ hm) hb, mul_sum]
  rw [sum_comm, sum_eq_single_of_mem 0 (mem_range.mpr hm)]
  · simp
  · intro j hj he
    simp_rw [div_pow, ← mul_div_assoc, ← sum_div, h j (mem_range.mp hj) he, zero_div]

theorem fromReads {z : ℂ} (hm : 0 < m) (hz : IsPrimitiveRoot z m)
    (v : ι → ℂ) (k : Fin g → ι → ℕ) (total : ι → ℕ) (out : Fin g → ι → ℕ)
    (split : ∀ a i, total i = out a i+k a i)
    (P : Fin g → (ι → ℂ) → (ι → ℂ)) (test : ∀ a, Reads m z v total (out a) (P a))
    (locality : ∀ a (f : ι → ℂ), Away k a f → ∀ x,
      P a (fun i => f i*x i) = fun i => f i*(P a x i)) :
    Balanced m (fun i => (Complex.normSq (v i):ℂ)) k := by
  intro a F ha
  apply Polynomial.funext
  intro t
  let f := fun i => eval t (F i)
  let w := fun i => (Complex.normSq (v i):ℂ)*f i
  have hf : Away k a f := by
    intro i l e
    unfold f
    rw [ha i l e]
  have h (j : ℕ) (hj : j < m) (he : j ≠ 0) : ∑ i, w i*(z^(k a i%m))^j = 0 := by
    have dec : move z total j v = move z (out a) j (move z (k a) j v) := by
      funext i
      simp only [move, split a i, pow_add, mul_pow, mul_assoc]
    have u := (test a).no j hj he
    rw [dec, (test a).commutes] at u
    have e := (test a).adjoint v (fun i => f i*move z (k a) j v i)
    rw [(test a).yes, locality a f hf, undoOutside hz hm _ _ _ u] at e
    simp only [Pi.zero_apply, mul_zero, dot, sum_const_zero] at e
    rw [← e]
    apply sum_congr rfl
    intro i _
    have reduce : z^(k a i%m) = z^(k a i) := by
      conv_rhs => rw [← Nat.mod_add_div (k a i) m, pow_add, pow_mul, hz.pow_eq_one]
      simp
    unfold w move
    rw [reduce, Complex.normSq_eq_conj_mul_self]
    ring
  have eq := sum_congr (s₁ := range m) rfl (fun b hb =>
    congrArg (fun u : ℂ => u*t^b) (weighted hm hz w (k a) h b (mem_range.mp hb)))
  simp only [sum_mul] at eq
  rw [sum_comm] at eq
  conv_rhs at eq => rw [sum_comm]
  simp [mul_ite, ite_mul, Nat.mod_lt _ hm, ← mul_sum, mul_assoc] at eq
  simpa [wheel, eval_finsetSum, w, f, mul_assoc] using eq

theorem reference (hm : 0 < m) (p : ι → ℂ) (unit : ∑ i, p i = 1)
    (k : Fin g → ι → ℕ) (h : Balanced m p k) (ref : ι → ℕ) (Q A B : ℕ)
    (fixed : ∀ i, (∑ a, k a i)+ref i = Q)
    (lo : ∀ i, A ≤ ref i) (hi : ∀ i, ref i ≤ B) :
    g*(m-1) ≤ B-A := by
  have t := width hm p unit k h (Q-B) (Q-A)
    (fun i => by have := fixed i; have := hi i; omega)
    (fun i => by have := fixed i; have := lo i; omega)
  omega

theorem tight (hm : 0 < m) (p : ι → ℂ) (unit : ∑ i, p i = 1)
    (k : Fin g → ι → ℕ) (h : Balanced m p k) (A : ℕ)
    (lo : ∀ i, A ≤ ∑ a, k a i) (hi : ∀ i, ∑ a, k a i ≤ A+g*(m-1)) :
    C (m:ℂ)^g * (∑ i, C (p i)*X^((∑ a, k a i)-A)) = wheel m ^ g := by
  obtain ⟨r,hr⟩ := trimmed hm p k h A lo
  have he := congrArg (eval (1:ℂ)) hr
  simp [wheel, eval_finsetSum, unit] at he
  have hr1 : eval 1 r = 1 := by
    apply mul_left_cancel₀ (show (m:ℂ)^g ≠ 0 by simp [hm.ne'])
    simpa using he.symm
  have rn : r ≠ 0 := by intro e; simp [e] at hr1
  have wn : wheel m ≠ 0 := by
    intro e
    have a : eval 1 (wheel m) = (m:ℂ) := by simp [wheel, eval_finsetSum]
    simp [e] at a
    exact (show (m:ℂ) ≠ 0 by exact_mod_cast hm.ne') a.symm
  have bound : (wheel m ^ g * r).natDegree ≤ g*(m-1) := by
    rw [← hr, ← map_pow]
    apply natDegree_mul_le.trans
    rw [natDegree_C, zero_add]
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply natDegree_mul_le.trans
    rw [natDegree_C, zero_add, natDegree_X_pow]
    have := hi i
    omega
  rw [natDegree_mul (pow_ne_zero _ wn) rn, natDegree_pow, degree hm] at bound
  have e := eq_C_of_natDegree_eq_zero (show r.natDegree = 0 by omega)
  rw [e,eval_C] at hr1
  rw [hr,e,hr1,map_one,mul_one]
end ActionJoint
