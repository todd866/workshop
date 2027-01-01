import ShearLoop

/-! The comparison uses the range of a low-rank approximation, without
assuming matched phases. See SHEAR_SCALE.md for the modelling assumptions. -/
namespace ShearScale
open Matrix Finset ShearLoop
noncomputable section

variable {ι : Type*} [Fintype ι]

def value (a : ℝ) (X : Matrix ι ι ℂ) := 2*a*(trace X).re - energy X

theorem envelope (X P : Matrix ι ι ℂ) {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1)
    (symm : Pᴴ = P) (proj : P*P = P) (rng : P*X = X) :
    value a X ≤ (trace P).re := by
  have pos : 0 ≤ (trace P).re := by
    simpa only [energy, symm, proj] using nonnegative P
  unfold value
  rw [work X P a symm proj rng]
  nlinarith [nonnegative (X - (a:ℂ) • P), mul_nonneg pos (show 0 ≤ 1-a^2 by nlinarith)]

theorem split (X Y : Matrix ι ι ℂ) :
    energy Y ≤ 2*energy X + 2*energy (X-Y) := by
  simp only [squares, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  simp only [Matrix.sub_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  nlinarith [sq_nonneg (2*(X j i).re-(Y j i).re), sq_nonneg (2*(X j i).im-(Y j i).im)]

theorem approximate (X Y P : Matrix ι ι ℂ) {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1)
    (symm : Pᴴ = P) (proj : P*P = P) (rng : P*Y = Y)
    (small : energy (X-Y) ≤ 1) (diag : (trace (X-Y)).re ≤ 1) :
    value a X ≤ 2*(trace P).re + 3 := by
  have hw := work Y P (2*a) symm proj rng
  have pos : 0 ≤ (trace P).re := by
    simpa only [energy, symm, proj] using nonnegative P
  rw [trace_sub, Complex.sub_re] at diag
  unfold value
  nlinarith [split X Y, nonnegative (Y - ((↑(2*a):ℂ) • P)),
    mul_nonneg pos (show 0 ≤ 1-a^2 by nlinarith),
    mul_le_mul_of_nonneg_left diag ha]

theorem error_bounds (E : Matrix ι ι ℂ) {D : ℝ} (hd : 0 < D)
    (dim : (Fintype.card ι : ℝ) = D)
    (small : ∀ i j, ‖E i j‖ ≤ 1/D) :
    energy E ≤ 1 ∧ (trace E).re ≤ 1 := by
  constructor
  · rw [squares]
    calc
      _ ≤ ∑ _i : ι, ∑ _j : ι, (1/D)^2 := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro j _
        rw [Complex.normSq_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) (small j i) 2
      _ = 1 := by
        simp only [sum_const, card_univ, nsmul_eq_mul, dim]
        field_simp
  · simp only [trace, diag_apply, Complex.re_sum]
    calc
      _ ≤ ∑ _i : ι, 1/D := sum_le_sum fun i _ =>
        (Complex.re_le_norm _).trans (small i i)
      _ = 1 := by simp [dim, hd.ne']

theorem rank_cost {p d s W : ℝ}
    (h : 1 ≤ d*s) (hp : p ≤ 256*d*s + 1) (hw : W ≤ 2*p+3) :
    W ≤ 517*d*s := by nlinarith

/-- Two resource pools with equal frequency in the lineage. -/
theorem resource_product {N d q a : ℝ} (hn : 0 < N) (hd : 0 < d) :
    (a*N^3*q / N^2) * (a*N^3*q / (N/d)^3) = a^2 * N * d^3 * q^2 := by
  field_simp

theorem transport {x : ℝ} (hx : 0 < x) :
    x*Real.exp (-4*x) ≤ 1 ∧ x*Real.exp (-4*x) ≤ x ∧
    x*Real.exp (-4*x)*x ≤ 1 := by
  have h := Real.add_one_le_exp (2*x)
  have hh := Real.add_one_le_exp (4*x)
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  refine ⟨(div_le_iff₀ (Real.exp_pos _)).mpr (by linarith),
    (div_le_iff₀ (Real.exp_pos _)).mpr (by nlinarith), ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _),
    show 4*x = 2*x+2*x by ring, Real.exp_add]
  nlinarith [Real.exp_pos (2*x)]

def merit (x v q : ℝ) := x*Real.exp (-4*x) * (v^3*q^2)

theorem limits {v q K : ℝ} (hv : 0 < v) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hk : 1 ≤ K) (eff : v^2*q ≤ K) :
    v^3*q^2 ≤ v^3 ∧ v^3*q^2*v ≤ K^2 ∧ v^3*q^2 ≤ K^2 := by
  have a := mul_le_mul_of_nonneg_left (show q^2 ≤ 1 by nlinarith) (pow_nonneg hv.le 3)
  have b := pow_le_pow_left₀ (show 0 ≤ v^2*q by positivity) eff 2
  have c : v^3*q^2*v ≤ K^2 := by nlinarith
  refine ⟨by linarith, c, ?_⟩
  rcases le_total v 1 with h|h
  · nlinarith [pow_le_pow_left₀ hv.le h 3]
  · nlinarith [show 0 ≤ v^3*q^2 by positivity]

/-- Every fixed positive fraction of the reference score confines both scales. -/
theorem selected {x v q K β : ℝ} (hx : 0 < x) (hv : 0 < v)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hk : 1 ≤ K)
    (eff : v^2*q ≤ K) (wins : β ≤ merit x v q) :
    β ≤ x*K^2 ∧ β*x ≤ K^2 ∧ β ≤ v^3 ∧ β*v ≤ K^2 ∧ β ≤ v^3*q^2 := by
  obtain ⟨h1,h2,h3⟩ := limits hv hq hq1 hk eff
  obtain ⟨e1,e2,e3⟩ := transport hx
  have h0 : 0 ≤ v^3*q^2 := by positivity
  unfold merit at wins
  have a : β ≤ v^3*q^2 := wins.trans (by nlinarith)
  refine ⟨wins.trans (mul_le_mul e2 h3 h0 hx.le), ?_, a.trans h1, ?_, a⟩
  · calc
      _ ≤ x*Real.exp (-4*x)*(v^3*q^2)*x := mul_le_mul_of_nonneg_right wins hx.le
      _ = (x*Real.exp (-4*x)*x)*(v^3*q^2) := by ring
      _ ≤ 1*K^2 := mul_le_mul e3 h3 h0 (by norm_num)
      _ = _ := one_mul _
  · exact (mul_le_mul_of_nonneg_right a hv.le).trans h2

theorem benchmark {x v : ℝ} (hx : 1/2 ≤ x) (hx1 : x ≤ 1)
    (hv : 1/2 ≤ v) : Real.exp (-4)/16 ≤ merit x v 1 := by
  have a : Real.exp (-4) ≤ Real.exp (-4*x) := Real.exp_le_exp.mpr (by linarith)
  have b := mul_le_mul hx a (Real.exp_pos _).le (show 0 ≤ x by linarith)
  have c := mul_le_mul b (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hv 3)
    (by norm_num) (mul_nonneg (by linarith) (Real.exp_pos _).le)
  unfold merit
  linarith

theorem register {v q β h : ℝ} (hv : 0 < v) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (win : β ≤ v^3*q^2) (rank : v^3*q ≤ h) : β ≤ h := by
  have a := mul_le_mul_of_nonneg_left (show q^2 ≤ q by nlinarith) (pow_nonneg hv.le 3)
  linarith

theorem address {N d b u : ℝ} (side : N=b*d) (hd : 0 < d) (hu : 0 < u) :
    b^3 / u^9 = ((N/u^4)/(d/u))^3 := by
  rw [side]
  field_simp

theorem one_pool {N d R : ℝ} (hd : 0 < d) (hr : 0 < R) (narrow : d < N) :
    d^3 * Real.exp (-2*N/R) < d^3 * Real.exp (-2*d/R) := by
  exact mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) hr)) (pow_pos hd 3)

theorem entry (X : Matrix ι ι ℂ) (i j : ι) : ‖X i j‖^2 ≤ energy X := by
  rw [squares, ← Complex.normSq_eq_norm_sq]
  exact (single_le_sum (f := fun k => Complex.normSq (X k j))
    (fun _ _ => Complex.normSq_nonneg _) (mem_univ i)).trans
      (single_le_sum (f := fun l => ∑ k, Complex.normSq (X k l))
      (fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _) (mem_univ j))

theorem gain [DecidableEq ι] (X : Matrix ι ι ℂ) (i : ι)
    {a D : ℝ} (hd : 1 ≤ D) (dim : (trace (1 : Matrix ι ι ℂ)).re = D)
    (ha : 0 ≤ a) (hb : a ≤ 1) (pos : 0 ≤ value a X) :
    ‖X i i‖ ≤ 2*D := by
  have e := entry (X - (a:ℂ) • (1 : Matrix ι ι ℂ)) i i
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at e
  unfold value at pos
  rw [work X 1 a (by simp) (by simp) (by simp), dim] at pos
  have n : ‖X i i - (a:ℂ)‖ ≤ D := by
    nlinarith [mul_nonneg (show 0 ≤ D by linarith) (show 0 ≤ 1-a^2 by nlinarith)]
  have t := norm_sub_norm_le (X i i) (a:ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha] at t
  linarith

theorem power_margin (d p : ℕ) (h : 6*d + 1 ≤ p) :
    2*(d^3)^2 ≤ 2^p := by
  calc
    _ = 2*d^6 := by ring
    _ ≤ 2*(2^d)^6 := by
      have a : d ≤ 2^d := (Nat.lt_two_pow_self).le
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a _)
    _ = 2^(6*d+1) := by rw [pow_succ 2 (6*d), mul_comm 6 d, pow_mul, mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h

theorem effective_width (X Y P : Matrix ι ι ℂ) {a D d s p : ℝ}
    (hd : 0 < D) (dim : (Fintype.card ι : ℝ) = D)
    (ha : 0 ≤ a) (hb : a ≤ 1)
    (symm : Pᴴ = P) (proj : P*P = P) (rng : P*Y = Y)
    (small : ∀ i j, ‖(X-Y) i j‖ ≤ 1/D) (rank : (trace P).re ≤ p)
    (h : 1 ≤ d*s) (hp : p ≤ 256*d*s + 1) :
    value a X ≤ 517*d*s := by
  obtain ⟨he, ht⟩ := error_bounds _ hd dim small
  exact rank_cost h hp (by linarith [approximate X Y P ha hb symm proj rng he ht])

/-- A shared random sample has bounded expected relative power even when
the probe positions are drawn afresh. The integral estimate is separate. -/
theorem random_probe {d k shell : ℝ} (hd : 0 < d) (hk : d^2 ≤ k)
    (hs : shell ≤ 13*d^2) : 2 + 4*shell/k ≤ 54 := by
  have h : 0 < k := by nlinarith
  rw [← le_sub_iff_add_le', div_le_iff₀ h]
  nlinarith

theorem shared_score {D P : ℝ} (hp : P ≤ 54*D) :
    D/54 ≤ 2*(1/54)*D - (1/54)^2*P := by linarith

theorem independent_score {D q : ℝ} (hd : 1 ≤ D) (hq : 0 ≤ q) (cap : D*q ≤ 1) :
    D*q^2 ≤ 1 := by
  have h1 : q ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right cap hq]

theorem shell_count (l : ℕ) (hl : 1 ≤ l) :
    (2*l+1)^3 - (2*l-1)^3 = 24*l^2+2 := by
  obtain ⟨j,rfl⟩ : ∃ j, l = j+1 := ⟨l-1, by omega⟩
  rw [show 2*(j+1)-1 = 2*j+1 by omega]
  exact Nat.sub_eq_of_eq_add (by ring)

/-- On common rows with equal weights the diagonal-pair and off-pair terms. -/
theorem pair_count {H D A : ℝ} (hh : 0 < H) :
    (H*D^2 + H*(H-1)*A)/H^2 = D^2/H + (1-1/H)*A := by
  field_simp

theorem uniform_gain {T P g : ℝ} (hp : 0 < P) :
    2*g*T - g^2*P ≤ T^2/P := by
  rw [le_div_iff₀ hp]
  nlinarith [sq_nonneg (T-g*P)]

theorem group_invasion {u b : ℝ} (hu : 0 < u) (h : 54^2 < b*u^3)
    : 1/u^3 < b/54^2 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

end
end ShearScale
