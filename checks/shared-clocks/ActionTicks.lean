import ActionShell

namespace ActionTicks
open Finset ActionShell

variable {K : ℕ} {z : ℂ}

theorem kernel (hk : 0 < K) (hz : IsPrimitiveRoot z K) (a b : ℕ)
    (ha : a < K) (hb : b < K) :
    (∑ j ∈ range K, (z^a/z^b)^j) = if a = b then (K:ℂ) else 0 := by
  have hn := pow_ne_zero b (hz.ne_zero hk.ne')
  split
  · next h => simp [h, div_self hn]
  · next h =>
      have he : z^a/z^b ≠ 1 := fun e => h (hz.pow_inj ha hb ((div_eq_one_iff_eq hn).mp e))
      apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr he)
      rw [geom_sum_mul, div_pow, ← pow_mul, ← pow_mul, mul_comm a K, mul_comm b K,
        pow_mul, pow_mul, hz.pow_eq_one, one_pow, one_pow]
      norm_num

variable {ι : Type} [Fintype ι]
def Perfect (K : ℕ) (z : ℂ) (p : ι → ℝ) (n : ι → ℕ) :=
  ∀ j < K, (∑ i, (p i : ℂ) * (z^(n i % K))^j) = if j = 0 then 1 else 0

theorem uniform (hk : 0 < K) (hz : IsPrimitiveRoot z K)
    (p : ι → ℝ) (n : ι → ℕ) (h : Perfect K z p n) (b : ℕ) (hb : b < K) :
    (∑ i, if n i % K = b then p i else 0) * (K:ℝ) = 1 := by
  have key : (∑ j ∈ range K, (∑ i, (p i : ℂ) * (z^(n i % K))^j)/(z^b)^j) = 1 := by
    rw [sum_congr rfl (fun j hj => congrArg (fun v : ℂ => v/(z^b)^j)
      (h j (mem_range.mp hj)))]
    simp [ite_div, hk]
  simp_rw [sum_div, mul_div_assoc, ← div_pow] at key
  rw [sum_comm] at key
  simp_rw [← mul_sum, kernel hk hz _ b (Nat.mod_lt _ hk) hb] at key
  have t : (∑ i, if n i % K = b then (p i:ℂ) else 0) * (K:ℂ) = 1 := by
    rw [sum_mul]
    simpa [mul_ite, ite_mul] using key
  apply Complex.ofReal_injective
  simpa [Complex.ofReal_sum, apply_ite Complex.ofReal] using t

theorem lower (hk : 0 < K) (hz : IsPrimitiveRoot z K)
    (p : ι → ℝ) (n : ι → ℕ) (hp : ∀ i, 0 ≤ p i) (h : Perfect K z p n) :
    (K:ℝ)-1 ≤ 2*(∑ i, p i * (n i:ℝ)) := by
  have aux : (∑ b ∈ range K, (b:ℝ)) =
      (∑ i, p i * ((n i % K : ℕ):ℝ)) * (K:ℝ) := by
    calc
      _ = ∑ b ∈ range K, ((∑ i, if n i % K = b then p i else 0) * K) * b :=
        sum_congr rfl fun b hb => by rw [uniform hk hz p n h b (mem_range.mp hb), one_mul]
      _ = _ := by
        simp_rw [sum_mul]
        rw [sum_comm]
        simp [ite_mul, Nat.mod_lt _ hk, mul_right_comm]
  have s : (∑ b ∈ range K, (b:ℝ))*2 = (K:ℝ)*(K-1) := by
    have t := congrArg Nat.cast (α := ℕ) (β := ℝ) (sum_range_id_mul_two K)
    push_cast [Nat.cast_sub hk] at t
    exact t
  have e := sum_le_sum (s := (univ : Finset ι)) fun i _ =>
    mul_le_mul_of_nonneg_left (show ((n i % K : ℕ):ℝ) ≤ n i by exact_mod_cast Nat.mod_le _ _) (hp i)
  rw [aux] at s
  apply le_trans _ (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 2))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < K by positivity)
  linarith

theorem consecutive (hk : 0 < K) (hz : IsPrimitiveRoot z K) :
    Perfect K z (fun _ : Fin K => (1:ℝ)/K) Fin.val := by
  intro j hj
  have t := kernel hk hz j 0 hj hk
  simp only [pow_zero, div_one] at t
  simp only [Nat.mod_eq_of_lt (Fin.isLt _), Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_natCast, ← mul_sum]
  have e : (∑ i : Fin K, (z^i.val)^j) = (∑ i ∈ range K, (z^j)^i) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ => by rw [← pow_mul, mul_comm, pow_mul]
  rw [e, t]
  split <;> simp [hk.ne']

theorem attained (hk : 0 < K) :
    2*(∑ i : Fin K, ((1:ℝ)/K)*i.val) = (K:ℝ)-1 := by
  have t := congrArg Nat.cast (α := ℕ) (β := ℝ) (sum_range_id_mul_two K)
  push_cast [Nat.cast_sub hk] at t
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun i : ℕ => (i:ℝ))]
  field_simp
  linarith

-- h denotes reduced Planck action. C is a separate test clock energy budget.
theorem frontier {R N M U : ℝ} (s : Shell R N M U) (E w D C h : ℝ)
    (he : 0 < E) (hw : 0 < w) (hd : 0 < D) (hh : 0 < h)
    (gap : D ≤ R/N) (crossing : w*R ≤ N) (j : ℕ)
    (hk : 0 < K) (hz : IsPrimitiveRoot z K)
    (p : ι → ℝ) (n : ι → ℕ) (hp : ∀ i, 0 ≤ p i) (ok : Perfect K z p n)
    (energy : 2*Real.pi*h*w*(∑ i, p i * (n i:ℝ)) ≤ C) :
    rate E w j ≤ 7/25/D ∧
    Real.pi*h*((K:ℝ)-1)*rate E w j ≤ 7/25*C := by
  refine ⟨(joint s E w D he hw hd gap crossing j).1, ?_⟩
  have r : rate E w j ≤ 7/25*w := by
    by_cases hj : j = 5
    · subst j; exact (fiveRate E w he hw).le
    rw [← fiveRate E w he hw]
    exact (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
      (ActionPeriod.five E w he hw j hj) hw) (by norm_num : (0:ℝ)<10)).le
  have hn : 0 ≤ (K:ℝ)-1 := by exact sub_nonneg.mpr (by exact_mod_cast hk)
  apply le_trans (mul_le_mul_of_nonneg_left r (by positivity))
  have e := mul_le_mul_of_nonneg_left (lower hk hz p n hp ok)
    (show 0 ≤ Real.pi*h*w by positivity)
  linarith

theorem feasible (hk : 0 < K) (hz : IsPrimitiveRoot z K) (C h w : ℝ)
    (hh : 0 < h) (hw : 0 < w) :
    (∃ p : Fin K → ℝ, (∀ i, 0 ≤ p i) ∧ Perfect K z p Fin.val ∧
      2*Real.pi*h*w*(∑ i, p i * (i.val:ℝ)) ≤ C) ↔
      Real.pi*h*((K:ℝ)-1)*w ≤ C := by
  constructor
  · rintro ⟨p,hp,ok,e⟩
    have t := mul_le_mul_of_nonneg_left (lower hk hz p Fin.val hp ok)
      (show 0 ≤ Real.pi*h*w by positivity)
    linarith
  · intro e
    refine ⟨fun _ => 1/K, fun _ => by positivity, consecutive hk hz, ?_⟩
    have t := congrArg (fun a : ℝ => Real.pi*h*w*a) (attained hk)
    linarith

theorem plateau {R N M U : ℝ} (s : Shell R N M U)
    (hk : 1 < K) (hz : IsPrimitiveRoot z K) (C h E : ℝ)
    (hc : 0 < C) (hh : 0 < h) (he : 0 < E) :
    ∃ w : ℝ, 0 < w ∧ w*R ≤ N ∧
    Perfect K z (fun _ : Fin K => (1:ℝ)/K) Fin.val ∧
    2*Real.pi*h*w*(∑ i : Fin K, ((1:ℝ)/K)*i.val) ≤ C ∧
    rate E w 5 = 7/25 * min (N/R) (C/(Real.pi*h*((K:ℝ)-1))) := by
  have hn := s.lapse
  have hr := s.radius
  have ht : 0 < (K:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hk)
  let q := Real.pi*h*((K:ℝ)-1)
  have hq : 0 < q := by unfold q; positivity
  let w := min (N/R) (C/q)
  have hw : 0 < w := lt_min (by positivity) (by positivity)
  have hp : 0 < K := by omega
  refine ⟨w, hw, (le_div_iff₀ hr).mp (min_le_left _ _), consecutive hp hz, ?_,
    fiveRate E w he hw⟩
  have e : w*q ≤ C := (le_div_iff₀ hq).mp (min_le_right _ _)
  unfold q at e
  have t := congrArg (fun a : ℝ => Real.pi*h*w*a) (attained hp)
  linarith

theorem areaCap {R N M U : ℝ} (s : Shell R N M U) (f w h : ℝ)
    (photon : R = 3*M) (fast : w*R = N)
    (cap : Real.pi*h*((K:ℝ)-1)*w ≤ f*M) :
    Real.pi*h*((K:ℝ)-1) ≤ f*N*R^2 := by
  have hr := s.radius
  have hn := s.lapse
  have hw : 0 < w := pos_of_mul_pos_left (fast.symm ▸ hn) hr.le
  have eq := areaRatio s f w photon fast
  rw [ActionPeriod.factor] at eq
  field_simp at eq
  apply le_of_mul_le_mul_right _ hw
  linarith
end ActionTicks
