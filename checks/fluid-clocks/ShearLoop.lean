import ShearRace

/-! Hidden input correlation, free gain and the clock at minimum shear cost.
The probability model and physical interpretation are in SHEAR_LOOP.md. -/
namespace ShearLoop
open Finset Matrix
open scoped Matrix ComplexConjugate
noncomputable section

section Input
variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

theorem odd_zero (flip : Ω ≃ Ω) (f : Ω → ℂ) (odd : ∀ s, f (flip s) = -f s) :
    ∑ s, f s = 0 := by
  have h := flip.sum_comp f
  simp only [odd, Finset.sum_neg_distrib] at h
  linear_combination -h / 2

/-- Tilt by a cubic sign statistic. The quadratic power stays fixed. -/
theorem tilted_power [DecidableEq ι] (flip : Ω ≃ Ω) (p : Ω → ℂ) (a : ι → ℂ)
    (X : ι → Ω → ℂ) (bias : Ω → ℂ)
    (joint : ∀ i j, ∑ s, p s * X i s * star (X j s) = if i = j then 1 else 0)
    (mass : ∀ s, p (flip s) = p s) (hb : ∀ s, bias (flip s) = -bias s)
    (hx : ∀ i s, X i (flip s) = -X i s) :
    let y := fun s => ∑ i, a i * X i s
    ∑ s, (1+bias s)*(p s*y s*star (y s)) = ∑ i, a i * star (a i) := by
  intro y
  have hy (s : Ω) : y (flip s) = -y s := by
    simp only [y, hx, mul_neg, Finset.sum_neg_distrib]
  have hz : ∑ s, bias s*(p s*y s*star (y s)) = 0 := by
    apply odd_zero flip
    intro s
    rw [hb, mass, hy, star_neg]
    ring
  simp only [add_mul, one_mul, sum_add_distrib, hz, add_zero]
  exact ShearRace.power_test p X a joint

/-- Every channel coefficient transfers linearly into the mean. -/
theorem mean (p : Ω → ℂ) (X : ι → Ω → ℂ) (a u : ι → ℂ)
    (avg : ∀ i, ∑ s, p s * X i s = u i) :
    ∑ s, p s * (∑ i, a i * X i s) = ∑ i, a i * u i := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← avg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring
end Input

section Projection
variable {ι : Type*} [Fintype ι]

def energy (X : Matrix ι ι ℂ) : ℝ := (trace (Xᴴ * X)).re

theorem squares (X : Matrix ι ι ℂ) :
    energy X = ∑ i, ∑ j, Complex.normSq (X j i) := by
  simp [energy, Matrix.trace, Matrix.mul_apply, Complex.re_sum,
    Complex.mul_re, Complex.normSq_apply]

theorem nonnegative (X : Matrix ι ι ℂ) : 0 ≤ energy X := by
  rw [squares]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => Complex.normSq_nonneg _

theorem zero_energy (X : Matrix ι ι ℂ) (hz : energy X = 0) : X = 0 := by
  rw [squares, sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg
    (fun j _ => Complex.normSq_nonneg _))] at hz
  ext i j
  have h := hz j (mem_univ _)
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)] at h
  exact Complex.normSq_eq_zero.mp (h i (mem_univ _))

/-- Completion on any supplied range projector. -/
theorem work (X P : Matrix ι ι ℂ) (a : ℝ)
    (symm : Pᴴ = P) (proj : P*P = P) (rangeX : P*X = X) :
    2*a*(trace X).re - energy X =
      a^2 * (trace P).re - energy (X - (a:ℂ) • P) := by
  have hh : Xᴴ * P = Xᴴ := by
    simpa only [Matrix.conjTranspose_mul, symm] using congrArg Matrix.conjTranspose rangeX
  unfold energy
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, symm,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, hh,
    Matrix.smul_mul, rangeX, Matrix.smul_mul, Matrix.mul_smul, proj]
  simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_conjTranspose,
    smul_eq_mul, Complex.star_def, Complex.conj_ofReal, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    zero_mul, sub_zero]
  ring
end Projection

/-- At most H readings produce an operator of rank at most H.
r denotes the trace of the projector onto the output range. -/
theorem sizes {D M H r c G a W : ℝ} (hd : 0 < D)
    (hc : 0 < c) (prof : c < G^2)
    (a0 : 0 ≤ a) (ag : a ≤ G) (r0 : 0 ≤ r)
    (rd : r ≤ D) (rh : r ≤ H) (hm : H ≤ M)
    (bound : W ≤ a^2*r) (wins : M*(G^2-c) ≤ W-D*c) :
    D=M ∧ H=M ∧ a=G ∧ W=D*G^2 := by
  have ha : a^2 ≤ G^2 := by nlinarith
  have hw : W ≤ G^2*r := bound.trans (mul_le_mul_of_nonneg_right ha r0)
  have high : D ≤ M := by
    nlinarith [mul_le_mul_of_nonneg_left (rh.trans hm) (sq_nonneg G)]
  have low : M ≤ D := by
    nlinarith [mul_le_mul_of_nonneg_left rd (sq_nonneg G)]
  have eq := high.antisymm low
  have top : W=D*G^2 := by
    nlinarith [mul_le_mul_of_nonneg_left rd (sq_nonneg G), eq]
  have hs : r = D := rd.antisymm (by nlinarith)
  have comp : G^2 ≤ a^2 := by
    apply le_of_mul_le_mul_right _ hd
    rw [hs] at bound
    nlinarith
  have he : a = G := ag.antisymm (by nlinarith)
  exact ⟨eq, by linarith, he, top⟩

theorem winner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X P : Matrix ι ι ℂ) (symm : Pᴴ = P) (proj : P*P = P) (rangeX : P*X = X)
    {D M H c G a : ℝ} (dim : (trace (1 : Matrix ι ι ℂ)).re = D)
    (hd : 0 < D) (hc : 0 < c) (prof : c < G^2)
    (a0 : 0 ≤ a) (ag : a ≤ G) (r0 : 0 ≤ (trace P).re)
    (rd : (trace P).re ≤ D) (rh : (trace P).re ≤ H) (hm : H ≤ M)
    (wins : M*(G^2-c) ≤ 2*a*(trace X).re - energy X - D*c) :
    D=M ∧ H=M ∧ a=G ∧ X=(G:ℂ) • (1 : Matrix ι ι ℂ) := by
  have bound := (work X P a symm proj rangeX).le.trans
    (sub_le_self _ (nonnegative _))
  obtain ⟨hD,hH,ha,top⟩ := sizes hd hc prof a0 ag r0 rd rh hm bound wins
  rw [ha, work X 1 G (by simp) (by simp) (by simp), dim] at top
  exact ⟨hD,hH,ha,sub_eq_zero.mp (zero_energy _ (by linarith))⟩

/-- A full-strength diagonal cross term forces equality in every slot. -/
theorem matching {n : ℕ} (w : Fin n → ℝ) (a b : Fin n → ℂ)
    (pos : ∀ i, 0 < w i)
    (unitA : ∀ i, Complex.normSq (a i) = 1) (unitB : ∀ i, Complex.normSq (b i) = 1)
    (mass : ∑ i, w i = 1) (agree : ∑ i, w i * (conj (a i)*b i).re = 1) :
    ∀ i, a i = b i := by
  have hz : ∑ i, w i * Complex.normSq (a i-b i) = 0 := by
    calc
      _ = ∑ i, (2*w i-2*(w i * (conj (a i)*b i).re)) := by
        apply sum_congr rfl
        intro i _
        have h := unitA i
        have k := unitB i
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.conj_re, Complex.conj_im] at h k ⊢
        linear_combination w i * h + w i * k
      _ = 0 := by rw [sum_sub_distrib, ← mul_sum, ← mul_sum, mass, agree]; norm_num
  intro i
  rw [sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (pos j).le
    (Complex.normSq_nonneg _))] at hz
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp
    ((mul_eq_zero.mp (hz i (mem_univ i))).resolve_left (pos i).ne'))

/-- A local zero of one factor supplies a positive integer at this gap. -/
theorem gap {m t q k : ℝ} {n : ℕ} (hm : 0 < m) (ht : 0 < t) (hq : q ≤ k)
    (hn : 0 < n) (zero : m*t*q = n) : 1 ≤ m*(t*k) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_le_mul_of_nonneg_left hq (mul_pos hm ht).le]

theorem clock {n : ℕ} (g : Fin n → ℝ) (spacing : ∀ i, 1 ≤ g i)
    (budget : ∑ i, g i ≤ n) : ∀ i, g i = 1 := by
  have h : ∑ i, (g i - 1) = 0 := by
    rw [sum_sub_distrib]
    have lower := Finset.sum_le_sum (s := Finset.univ) (fun i _ => spacing i)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at lower ⊢
    linarith
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (spacing i))] at h
  exact fun i => sub_eq_zero.mp (h i (mem_univ _))

def cost (k L : ℝ) := k*L + L^3/(3*k)

theorem shortest {k L U : ℝ} (hk : 0 < k) (hl : 0 < L) (hu : L ≤ U)
    (tie : cost k U ≤ cost k L) : U = L := by
  have a := div_le_div_of_nonneg_right (pow_le_pow_left₀ hl.le hu 3)
    (show 0 ≤ 3*k by positivity)
  unfold cost at tie
  nlinarith

theorem cost_square {k L : ℝ} (hk : 0 < k) (hl : 0 < L) :
    L^2 ≤ cost k L := by
  unfold cost
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 3*k)]
  nlinarith [mul_nonneg hl.le (sq_nonneg (L-3*k/2)),
    mul_pos hl (sq_pos_of_pos hk)]

theorem first_contact {r G z : ℝ} (rise : 0 < r) (signal : 0 < G) (probe : 0 < z) :
    0 < 2*r*G*z := by positivity

/-- At a saturated prefix a frozen bank bounds the joint rank, even with new slots. -/
theorem frozen {r h a G W : ℝ} (r0 : 0 ≤ r) (rh : r ≤ h)
    (a0 : 0 ≤ a) (ag : a ≤ G) (bound : W ≤ a^2*r) :
    W ≤ G^2*h := by
  exact bound.trans (mul_le_mul (by nlinarith) rh r0 (sq_nonneg _))

/-- Reoptimising gain on h orthogonal rows covers one more channel at each step. -/
theorem prefix_score {D h G : ℝ} (hd : 0 < D) (hh : 0 < h) :
    2*G*((G*h/D)*D) - (G*h/D)^2*(D^2/h) = G^2*h := by
  field_simp
  ring

theorem one_more {h G D c : ℝ} (hg : 0 < G) :
    G^2*h - D*c < G^2*(h+1) - D*c := by
  nlinarith [sq_pos_of_pos hg]

/-- Strictly increasing total probe rate selects the smallest positive multipliers. -/
theorem slowest {m a b : ℝ} (hm : 0 < m) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (wins : a + m*b + m^2 ≤ 1 + m + m^2) : a = 1 ∧ b = 1 := by
  constructor <;> nlinarith

/-- Parameterise the sample budget independently of the side. -/
theorem counts {N d b : ℕ} (side : N = b*d) :
    b^3 * d^3 = N^3 := by rw [side, mul_pow]

end
end ShearLoop
