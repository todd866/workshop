import Mathlib

/-! A sharp time window for a homogeneous scalar tower. See CLOCK_LAG.md.
The continuum cone estimate and the smooth Fourier construction are analytic inputs.
These statements do not assert a preferred cosmological clock. -/

namespace ClockLag
open Set Filter Topology
noncomputable section

/-! For one mode, B = a³, v = φ' and u = m φ.
P = B(v² + u²), r = B(v² − u²), s = −2 Bvu. -/

section Modes
variable {B v u : ℝ → ℝ} {t m H : ℝ}

theorem energy_mode (hb : HasDerivAt B (3*H*B t) t)
    (hv : HasDerivAt v (-3*H*v t - m*u t) t) (hu : HasDerivAt u (m*v t) t) :
    HasDerivAt (fun x => B x * (v x ^ 2 + u x ^ 2))
      (-3*H*(B t * (v t ^ 2 - u t ^ 2))) t := by
  convert hb.mul ((hv.pow 2).add (hu.pow 2)) using 1
  simp only [Pi.add_apply, Pi.pow_apply]
  ring

theorem pressure_mode (hb : HasDerivAt B (3*H*B t) t)
    (hv : HasDerivAt v (-3*H*v t - m*u t) t) (hu : HasDerivAt u (m*v t) t) :
    HasDerivAt (fun x => B x * (v x ^ 2 - u x ^ 2))
      (2*m*(-2*B t*v t*u t) - 3*H*(B t * (v t ^ 2 + u t ^ 2))) t := by
  convert hb.mul ((hv.pow 2).sub (hu.pow 2)) using 1
  simp only [Pi.sub_apply, Pi.pow_apply]
  ring

theorem quadrature_mode (hb : HasDerivAt B (3*H*B t) t)
    (hv : HasDerivAt v (-3*H*v t - m*u t) t) (hu : HasDerivAt u (m*v t) t) :
    HasDerivAt (fun x => -2*B x*v x*u x) (-2*m*(B t * (v t ^ 2 - u t ^ 2))) t := by
  convert (((hb.const_mul (-2)).mul hv).mul hu) using 1
  simp only [Pi.mul_apply]
  ring

theorem transport (P r s c q m H : ℝ) :
    (2*m*s - 3*H*P)*c + (-2*m*r)*q = 2*m*(s*c-r*q) - 3*H*(P*c) := by ring

theorem even_part (r s c q : ℝ) : (r*c+s*q + (r*c+s*(-q)))/2 = r*c := by ring

theorem volume_acceleration (H B κ ρ p : ℝ) (constraint : 3*H^2 = κ*ρ) :
    3*(-κ/2*(ρ+p))*B + 3*H*(3*H*B) = 3*κ/4*(2*B*ρ-2*B*p) := by
  linear_combination 3*B*constraint

theorem acceleration_error (P R D G : ℝ) (law : G = R-P) :
    |G-D| ≤ |R-D| + |P| := by
  rw [law, show R-P-D = R-D-P by ring]
  exact abs_sub _ _

end Modes

def mass (f : ℝ → ℝ) (t : ℝ) := ∫ x in (0:ℝ)..t, |f x|

theorem mass_deriv {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (mass f) |f t| t := by
  exact intervalIntegral.integral_hasDerivAt_right (hf.abs.intervalIntegrable 0 t)
    (hf.abs.stronglyMeasurable.stronglyMeasurableAtFilter) hf.abs.continuousAt

theorem mass_nonneg (f : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ mass f t :=
  intervalIntegral.integral_nonneg ht fun x _ => abs_nonneg (f x)

theorem mass_zero {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ x ∈ Icc 0 t, f x = 0) : mass f t = 0 := by
  unfold mass
  calc
    _ = ∫ _x in (0:ℝ)..t, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht]
      exact fun x hx => by simp [h x hx]
    _ = 0 := by simp

/-- G is the normalized acceleration difference, D the free cosine contrast.
The second-kind Volterra estimate is the only dynamics assumed here. -/
def Bound (D G : ℝ → ℝ) (K T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, |G t - D t| ≤ K * mass D t

theorem inverse_integral {D G : ℝ → ℝ} {K T : ℝ} (hd : Continuous D)
    (hg : Continuous G) (hk : 0 ≤ K) (h : Bound D G K T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    mass D t ≤ Real.exp (K*t) * mass G t := by
  let F := fun x => mass G x - Real.exp (-(K*x))*mass D x
  let F' := fun x => |G x| - (Real.exp (-(K*x))*(-K)*mass D x +
      Real.exp (-(K*x))*|D x|)
  have derivF (x : ℝ) : HasDerivAt F (F' x) x := by
    have de : HasDerivAt (fun y => -(K*y)) (-K) x := by
      have dk : HasDerivAt (fun y : ℝ => K*y) K x := by
        simpa only [mul_one] using (hasDerivAt_id' x).const_mul K
      exact dk.neg
    exact (mass_deriv hg x).sub (de.exp.mul (mass_deriv hd x))
  have pos (x : ℝ) (hx : x ∈ Icc 0 T) : 0 ≤ F' x := by
    have a : |D x| ≤ |G x| + K*mass D x := by
      have := abs_sub (G x) (G x-D x)
      rw [sub_sub_cancel] at this
      exact this.trans (add_le_add_right (h x hx) _)
    have b := mul_le_mul_of_nonneg_left a (Real.exp_pos (-(K*x))).le
    have c := mul_le_mul_of_nonneg_right
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hk hx.1))) (abs_nonneg (G x))
    unfold F'
    linarith
  have mon : MonotoneOn F (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (fun x _ => (derivF x).continuousAt.continuousWithinAt)
      (fun x _ => (derivF x).hasDerivWithinAt) (fun x hx => pos x (interior_subset hx))
  have cmp := mon (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  have base : F 0 = 0 := by simp [F, mass]
  rw [base] at cmp
  have b := sub_nonneg.mp cmp
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at b
  exact b

theorem inverse_point {D G : ℝ → ℝ} {K T : ℝ} (hd : Continuous D)
    (hg : Continuous G) (hk : 0 ≤ K) (h : Bound D G K T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |D t| ≤ |G t| + K * (Real.exp (K*t) * mass G t) := by
  have tri := abs_sub (G t) (G t-D t)
  rw [sub_sub_cancel] at tri
  exact tri.trans (add_le_add_right ((h t ht).trans
    (mul_le_mul_of_nonneg_left (inverse_integral hd hg hk h ht) hk)) _)

theorem zero_iff {D G : ℝ → ℝ} {K T : ℝ} (hd : Continuous D)
    (hg : Continuous G) (hk : 0 ≤ K) (h : Bound D G K T) :
    (∀ t ∈ Icc 0 T, G t = 0) ↔ ∀ t ∈ Icc 0 T, D t = 0 := by
  constructor
  · intro silent t ht
    have c := inverse_point hd hg hk h ht
    have z := mass_zero ht.1 (fun x hx => silent x ⟨hx.1, hx.2.trans ht.2⟩)
    simpa [silent t ht, z] using c
  · intro hidden t ht
    have c := h t ht
    have z := mass_zero ht.1 (fun x hx => hidden x ⟨hx.1, hx.2.trans ht.2⟩)
    simpa [hidden t ht, z] using c

/-- Both characteristic integrations of the free difference reduce to this
bound, since the arguments move with unit speed inside [−τ,τ]. -/
theorem segment {D : ℝ → ℝ} (hd : Continuous D) (he : ∀ x, D (-x) = D x)
    {a b τ : ℝ} (ha : -τ ≤ a) (hab : a ≤ b) (hb : b ≤ τ) :
    (∫ x in a..b, |D x|) ≤ 2 * mass D τ := by
  have sym : (∫ x in -τ..0, |D x|) = mass D τ := by
    have h := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := τ)
      (fun x => |D x|)
    simpa only [neg_zero, he, mass] using h.symm
  have mono := intervalIntegral.integral_mono_interval ha hab hb
    (Filter.Eventually.of_forall (fun x => abs_nonneg (D x)))
    (hd.abs.intervalIntegrable (-τ) τ (μ := MeasureTheory.volume))
  have sum := intervalIntegral.integral_add_adjacent_intervals
    (hd.abs.intervalIntegrable (-τ) 0 (μ := MeasureTheory.volume))
    (hd.abs.intervalIntegrable 0 τ (μ := MeasureTheory.volume))
  rw [← sum, sym] at mono
  unfold mass at *
  linarith

theorem cone_paths {D : ℝ → ℝ} (hd : Continuous D) (he : ∀ x, D (-x) = D x)
    {x t τ : ℝ} (ht : 0 ≤ t) (hx : |x| ≤ τ-t) :
    (∫ u in (0:ℝ)..t, |D (x+u)|) ≤ 2 * mass D τ ∧
    (∫ u in (0:ℝ)..t, |D (x+t-u)|) ≤ 2 * mass D τ := by
  obtain ⟨l, r⟩ := abs_le.mp hx
  rw [intervalIntegral.integral_comp_add_left (fun s => |D s|) x,
      intervalIntegral.integral_comp_sub_left (fun s => |D s|) (x+t)]
  constructor <;> apply segment hd he <;> linarith

theorem cone_growth {E : ℝ → ℝ} {A b τ : ℝ} (hc : Continuous E)
    (hb : 0 ≤ b) (ht : 0 ≤ τ)
    (h : ∀ t ∈ Icc 0 τ, |E t| ≤ A + b * mass E t) :
    |E τ| ≤ Real.exp (b*τ) * A := by
  let F := fun x => Real.exp (-(b*x)) * (A + b * mass E x)
  let F' := fun x => Real.exp (-(b*x)) * (-b) * (A+b*mass E x) +
      Real.exp (-(b*x)) * (b*|E x|)
  have derivF (x : ℝ) : HasDerivAt F (F' x) x := by
    have db : HasDerivAt (fun y : ℝ => b*y) b x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul b
    exact db.neg.exp.mul (((mass_deriv hc x).const_mul b).const_add A)
  have sign (x : ℝ) (hx : x ∈ Icc 0 τ) : F' x ≤ 0 := by
    have c := mul_le_mul_of_nonneg_left (h x hx)
      (mul_nonneg (Real.exp_pos (-(b*x))).le hb)
    unfold F'
    linarith
  have mon : AntitoneOn F (Icc 0 τ) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 τ)
      (fun x _ => (derivF x).continuousAt.continuousWithinAt)
      (fun x _ => (derivF x).hasDerivWithinAt) (fun x hx => sign x (interior_subset hx))
  have cmp := mon (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have base : F 0 = A := by simp [F, mass]
  rw [base] at cmp
  unfold F at cmp
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at cmp
  exact (h τ (right_mem_Icc.mpr ht)).trans cmp

/-- The cone envelope may depend on its final time. The coefficients must be
uniform on the finite horizon. -/
theorem cone_to_bound {D G : ℝ → ℝ} {a b T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ τ ∈ Icc 0 T, ∃ E : ℝ → ℝ, Continuous E ∧ |G τ-D τ| ≤ |E τ| ∧
       ∀ t ∈ Icc 0 τ, |E t| ≤ a * mass D τ + b * mass E t) :
    Bound D G (Real.exp (b*T)*a) T := by
  intro τ ht
  obtain ⟨E, hc, he, hp⟩ := h τ ht
  rw [mul_assoc]
  exact (he.trans (cone_growth hc hb ht.1 hp)).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hb))
      (mul_nonneg ha (mass_nonneg D ht.1)))

/-! Translated copies of one pulse on the Fourier circle. At small lag
only self-pairs contribute. At lag b each copy meets the next one. -/

open Finset in
def train (σ : ℝ) (J : ℕ) (c : ℕ → ℕ → ℝ) :=
  ∑ i ∈ range (J+1), ∑ j ∈ range (J+1), σ^i * σ^j * c i j

theorem sign_square {σ : ℝ} (hs : σ^2 = 1) (i : ℕ) : σ^i * σ^i = 1 := by
  rw [← mul_pow, ← pow_two, hs, one_pow]

theorem train_early {σ x : ℝ} (hs : σ^2 = 1) (J : ℕ) :
    train σ J (fun i j => if j = i then x else 0) = (J+1:ℝ)*x := by
  simp [train, mul_ite, sign_square hs]
  rw [Finset.sum_congr rfl (g := fun _ => x) (fun i hi => by simp [Nat.le_of_lt_succ (Finset.mem_range.mp hi)])]
  simp

theorem train_meet {σ x : ℝ} (hs : σ^2 = 1) (J : ℕ) :
    train σ J (fun i j => if j = i+1 then x else 0) = (J:ℝ)*σ*x := by
  unfold train
  have term (i : ℕ) : (∑ j ∈ Finset.range (J+1),
      σ^i * σ^j * (if j = i+1 then x else 0)) = if i < J then σ*x else 0 := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range, Nat.succ_lt_succ_iff,
      pow_succ, ← mul_assoc, sign_square hs, one_mul]
  simp_rw [term]
  rw [Finset.sum_range_succ]
  simp only [lt_self_iff_false, ↓reduceIte, add_zero]
  rw [Finset.sum_congr rfl (g := fun _ => σ*x) (fun i hi => by simp [Finset.mem_range.mp hi])]
  simp [mul_assoc]

theorem no_slow_modes {n q : ℕ} {μ : ℝ} (hq : 0 < q) (hm : 0 < μ) (hn : q^2 < n) :
    μ * (q:ℝ) < μ * n / q := by
  have h : (q:ℝ)^2 < n := by exact_mod_cast hn
  rw [lt_div_iff₀ (by exact_mod_cast hq : 0 < (q:ℝ)), mul_assoc, ← pow_two]
  exact mul_lt_mul_of_pos_left h hm

theorem high_pass_kills {n N : ℕ} (hn : n ≤ N) (f : ℕ → ℝ) :
    ∏ j ∈ Finset.range (N+1), (f j - f n) = 0 := by
  exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) (sub_self _)

theorem virial_sup {S P₀ e : ℝ} (hs : 0 ≤ S) (he : e ≤ 1/2)
    (h : S ≤ P₀ + e*S) : S ≤ 2*P₀ := by nlinarith

theorem energy_control {P S P₀ e : ℝ} (hs : S ≤ 2*P₀) (he : 0 ≤ e)
    (h : |P-P₀| ≤ e*S) : |P-P₀| ≤ 2*e*P₀ := by
  nlinarith

/-- I is the integral of H², e = 3H₀/(2M). -/
theorem pressure_control {P₀ S I H₀ M R C : ℝ}
    (hp : 0 ≤ P₀) (hh : 0 ≤ H₀) (hm : 0 < M) (hs : S ≤ 2*P₀)
    (hi : 0 ≤ I) (hi' : I ≤ H₀)
    (h : |R-C| ≤ 3/(2*M) * (H₀*P₀ + H₀*S + 3*S*I)) :
    |R-C| ≤ 9*(3*H₀/(2*M))*P₀ := by
  have aux : H₀*P₀ + H₀*S + 3*S*I ≤ 9*H₀*P₀ := by
    nlinarith [mul_le_mul_of_nonneg_left hs hh, mul_le_mul_of_nonneg_right hs hi,
      mul_le_mul_of_nonneg_left hi' hp]
  refine h.trans ((mul_le_mul_of_nonneg_left aux (show 0 ≤ 3/(2*M) by positivity)).trans ?_)
  exact le_of_eq (by ring)

theorem aligned_pressure {P P₀ e R C : ℝ}
    (hp : 0 < P₀) (he : e ≤ 3/200) (hP : |P-P₀| ≤ 2*e*P₀)
    (hR : |R-C| ≤ 9*e*P₀) (hc : 3/4*P₀ ≤ C) : P/2 < R := by
  have bound := mul_le_mul_of_nonneg_right he hp.le
  obtain ⟨_, a⟩ := abs_le.mp hP
  obtain ⟨b, _⟩ := abs_le.mp hR
  linarith

def acceleration (P R : ℝ) := -(1+3*(R/P))/2

theorem opposite_acceleration {P Q R S : ℝ} (hp : 0 < P) (hq : 0 < Q)
    (hr : P/2 < R) (hs : Q/2 < -S) :
    acceleration P R < -5/4 ∧ 1/4 < acceleration Q S := by
  have a : 1/2 < R/P := (lt_div_iff₀ hp).mpr (by linarith)
  have b : S/Q < -1/2 := (div_lt_iff₀ hq).mpr (by linarith)
  unfold acceleration
  constructor <;> linarith

/-- A pressure episode cannot sustain acceleration beyond this duration.
The derivative lower bound follows from A' = −R when R ≤ −P/3. -/
theorem episode {A : ℝ → ℝ} {x y M lo hi : ℝ}
    (hm : 0 < M) (hl : 0 < lo) (hxy : x ≤ y)
    (hx : |A x| ≤ hi/(2*M)) (hy : |A y| ≤ hi/(2*M))
    (hc : Continuous A) (hd : ∀ t ∈ Ioo x y, ∃ v, HasDerivAt A v t ∧ lo/3 ≤ v) :
    y-x ≤ 3*hi/(M*lo) := by
  let F := fun t => A t - lo/3*t
  have mon : MonotoneOn F (Icc x y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc x y) (by unfold F; fun_prop)
    · rw [interior_Icc]
      intro t ht
      obtain ⟨v, hv, _⟩ := hd t ht
      exact (hv.differentiableAt.sub (by fun_prop)).differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨v, hv, hv'⟩ := hd t ht
      have hf : HasDerivAt F (v-lo/3) t := by
        have dd : HasDerivAt (fun s : ℝ => lo/3*s) (lo/3) t := by
          simpa only [mul_one] using (hasDerivAt_id' t).const_mul (lo/3)
        exact hv.sub dd
      rw [hf.deriv]
      exact sub_nonneg.mpr hv'
  have h := mon (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
  unfold F at h
  have c : (y - x) * lo ≤ 3 * hi / M := by
    rw [show 3 * hi / M = 6 * (hi/(2*M)) by ring]
    linarith [(abs_le.mp hx).1, (abs_le.mp hy).2]
  rw [le_div_iff₀ (mul_pos hm hl)]
  convert (le_div_iff₀ hm).mp c using 1
  ring

theorem mass_spacing {H₀ M : ℝ} (hh : 0 < H₀) (hm : 100*H₀ ≤ M) :
    3*H₀/(2*M) ≤ 3/200 := by
  rw [div_le_iff₀ (by linarith : 0 < 2*M)]
  linarith

theorem delayed_signs {P₀ P Q R S C e : ℝ} (hp : 0 < P₀) (he : e ≤ 3/200)
    (hc : 3/4*P₀ ≤ C) (hP : |P-P₀| ≤ 2*e*P₀) (hQ : |Q-P₀| ≤ 2*e*P₀)
    (hR : |R-C| ≤ 9*e*P₀) (hS : |S-(-C)| ≤ 9*e*P₀) :
    acceleration P R < -5/4 ∧ 1/4 < acceleration Q S := by
  have bound := mul_le_mul_of_nonneg_right he hp.le
  have neg : |-S-C| ≤ 9*e*P₀ := by
    rw [show -S-C = -(S-(-C)) by ring, abs_neg]
    exact hS
  exact opposite_acceleration (by linarith [(abs_le.mp hP).1])
    (by linarith [(abs_le.mp hQ).1]) (aligned_pressure hp he hP hR hc)
    (aligned_pressure hp he hQ neg hc)

/-- The correlation has period 2L. Its restriction to [0,L] fixes it everywhere. -/
theorem reflect_period {D : ℝ → ℝ} {L : ℝ} (hl : 0 < L)
    (he : ∀ t, D (-t) = D t) (hp : Function.Periodic D (2*L))
    (hz : ∀ t ∈ Icc 0 L, D t = 0) (x : ℝ) : D x = 0 := by
  have hp2 : 0 < 2*L := by linarith
  let n : ℤ := ⌊x/(2*L)⌋
  let r := x - n • (2*L)
  have hr : D r = D x := (hp.zsmul n).sub_eq x
  have ha : 0 ≤ r := by
    dsimp only [r]
    rw [zsmul_eq_mul]
    exact sub_nonneg.mpr ((le_div_iff₀ hp2).mp (Int.floor_le _))
  have hb : r < 2*L := by
    have hx : x < ((n:ℝ)+1)*(2*L) := (div_lt_iff₀ hp2).mp (Int.lt_floor_add_one _)
    dsimp only [r]
    rw [zsmul_eq_mul]
    linarith
  rw [← hr]
  by_cases h : r ≤ L
  · exact hz r ⟨ha, h⟩
  · rw [← hp.sub_eq r, ← he (r-2*L)]
    exact hz _ ⟨by linarith, by linarith⟩

theorem full_window {D G : ℝ → ℝ} {L : ℝ}
    (hd : Continuous D) (hg : Continuous G)
    (hb : ∀ T, 0 ≤ T → ∃ K, 0 ≤ K ∧ Bound D G K T)
    (hl : 0 < L) (he : ∀ t, D (-t) = D t) (hp : Function.Periodic D (2*L))
    (hs : ∀ t ∈ Icc 0 L, G t = 0) (x : ℝ) (hx : 0 ≤ x) : G x = 0 := by
  obtain ⟨K, hk, h⟩ := hb L hl.le
  have hz := reflect_period hl he hp ((zero_iff hd hg hk h).mp hs)
  obtain ⟨K', hk', h'⟩ := hb x hx
  exact (zero_iff hd hg hk' h').mpr (fun t _ => hz t) x ⟨hx, le_rfl⟩

theorem delayed_difference {D G : ℝ → ℝ} {T L K : ℝ}
    (hd : Continuous D) (hg : Continuous G) (hk : 0 ≤ K) (h : Bound D G K L)
    (ht : T ≤ L) (gap : ∀ t ∈ Icc 0 T, D t = 0)
    (later : ∃ t ∈ Icc 0 L, D t ≠ 0) :
    (∀ t ∈ Icc 0 T, G t = 0) ∧ ∃ t ∈ Ioc T L, G t ≠ 0 := by
  have hT : Bound D G K T := fun t pt => h t ⟨pt.1, pt.2.trans ht⟩
  have early := (zero_iff hd hg hk hT).mpr gap
  refine ⟨early, ?_⟩
  by_contra! silent
  obtain ⟨y, hy, diff⟩ := later
  apply diff
  apply (zero_iff hd hg hk h).mp _ y hy
  intro t pt
  rcases le_or_gt t T with a | a
  · exact early t ⟨pt.1, a⟩
  · exact silent t ⟨a, pt.2⟩

/-- Each signed cosine coefficient can be realized using two populations of
nonnegative squared initial speeds. No negative-energy fields are needed. -/
theorem split_weight (d : ℝ) :
    (Real.sqrt (max d 0))^2 - (Real.sqrt (max (-d) 0))^2 = d := by
  rw [Real.sq_sqrt (le_max_right _ _), Real.sq_sqrt (le_max_right _ _)]
  rcases le_total 0 d with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

theorem minimum_power (x y : ℝ) : |x^2-y^2| ≤ x^2+y^2 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]

theorem split_saturates (d : ℝ) :
    (Real.sqrt (max d 0))^2 + (Real.sqrt (max (-d) 0))^2 = |d| := by
  rw [Real.sq_sqrt (le_max_right _ _), Real.sq_sqrt (le_max_right _ _)]
  rcases le_total 0 d with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]

theorem initial_equal {d : ℕ → ℝ} {a b : ℝ}
    (ha : HasSum (fun i => (Real.sqrt (max (d i) 0))^2) a)
    (hb : HasSum (fun i => (Real.sqrt (max (-(d i)) 0))^2) b)
    (hz : HasSum d 0) : a = b := by
  have hs := ha.sub hb
  simp only [split_weight] at hs
  exact sub_eq_zero.mp (hs.unique hz)

theorem scalar_mode_unit (P r s B v u : ℝ) (hp : P = B*(v^2+u^2))
    (hr : r = B*(v^2-u^2)) (hs : s = -2*B*v*u) : r^2+s^2 = P^2 := by
  rw [hr, hs, hp]
  ring

end
end ClockLag

#print axioms ClockLag.energy_mode
#print axioms ClockLag.pressure_mode
#print axioms ClockLag.quadrature_mode
#print axioms ClockLag.transport
#print axioms ClockLag.even_part
#print axioms ClockLag.volume_acceleration
#print axioms ClockLag.acceleration_error
#print axioms ClockLag.mass_deriv
#print axioms ClockLag.mass_nonneg
#print axioms ClockLag.mass_zero
#print axioms ClockLag.inverse_integral
#print axioms ClockLag.inverse_point
#print axioms ClockLag.zero_iff
#print axioms ClockLag.segment
#print axioms ClockLag.cone_paths
#print axioms ClockLag.cone_growth
#print axioms ClockLag.cone_to_bound
#print axioms ClockLag.sign_square
#print axioms ClockLag.train_early
#print axioms ClockLag.train_meet
#print axioms ClockLag.no_slow_modes
#print axioms ClockLag.high_pass_kills
#print axioms ClockLag.virial_sup
#print axioms ClockLag.energy_control
#print axioms ClockLag.pressure_control
#print axioms ClockLag.aligned_pressure
#print axioms ClockLag.opposite_acceleration
#print axioms ClockLag.episode
#print axioms ClockLag.mass_spacing
#print axioms ClockLag.delayed_signs
#print axioms ClockLag.reflect_period
#print axioms ClockLag.full_window
#print axioms ClockLag.delayed_difference
#print axioms ClockLag.split_weight
#print axioms ClockLag.minimum_power
#print axioms ClockLag.split_saturates
#print axioms ClockLag.initial_equal
#print axioms ClockLag.scalar_mode_unit
