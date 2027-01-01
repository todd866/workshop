import Mathlib

/-! Exact gap inequalities and matching comparisons for CLOCK_PAIRING.md.
The continuous rotor Hilbert space and the Gibbs trace interpretation
of the two-level block are given in the note. -/

namespace ClockPairing
noncomputable section
open Real Finset

/-- Swap the two rest sectors while leaving the two opposite boosts
in place. Energies h₁,h₂ can contain arbitrary hidden labels. -/
def level (h₁ h₂ u n k s : ℝ) :=
  (h₁+2*u*k*s+n*u*k^2) + (h₂+2*u*(-k)*(-s)+n*u*(-k)^2)

theorem zero_momentum (n k s : ℝ) : n*k+s+(n*(-k)-s)=0 := by ring

theorem hidden_cancels (h₁ h₂ u n k : ℝ) :
    level h₁ h₂ u n k 1 - level h₂ h₁ u n k (-1) = 8*u*k := by
  unfold level; ring

theorem common_sum (h₁ h₂ u n k : ℝ) :
    level h₁ h₂ u n k 1 + level h₂ h₁ u n k (-1) =
    2*(h₁+h₂+2*n*u*k^2) := by unfold level; ring

theorem exchange_square (x j p q : ℝ) :
    x*(x*p-j*q)-j*(-j*p-x*q) = (x^2+j^2)*p ∧
    -j*(x*p-j*q)-x*(-j*p-x*q) = (x^2+j^2)*q := by
  constructor <;> ring

theorem commutes_iff (a b v : ℝ) (hv : v ≠ 0) :
    (a-b)*v - v*(b-a) = 0 ↔ a=b := by
  rw [show (a-b)*v - v*(b-a) = 2*(a-b)*v by ring]
  simp [hv, sub_eq_zero]

/-- MVT with a pointwise positive derivative witness. -/
theorem rising {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Set.Icc a b))
    (hd : ∀ y ∈ Set.Ioo a b, ∃ d : ℝ, HasDerivAt f d y ∧ 0 < d) :
    f a < f b := by
  obtain ⟨y,hy,e⟩ := exists_deriv_eq_slope f hab hc (fun y h => by
    obtain ⟨d,dd,_⟩ := hd y h
    exact dd.differentiableAt.differentiableWithinAt)
  obtain ⟨d,dd,h⟩ := hd y hy
  rw [dd.deriv] at e
  rw [e, lt_div_iff₀ (sub_pos.mpr hab), zero_mul] at h
  exact sub_pos.mp h

theorem sh_gap {x : ℝ} (hx : 0 < x) : 0 < x*cosh x - sinh x := by
  have h := rising (f := fun y => y*cosh y - sinh y) hx (by fun_prop) (by
    intro y hy
    have hp := sinh_pos_iff.mpr hy.1
    exact ⟨_, ((hasDerivAt_id' y).mul (hasDerivAt_cosh y)).sub (hasDerivAt_sinh y),
      by nlinarith [mul_pos hy.1 hp]⟩)
  simpa using h

theorem ch_gap {x : ℝ} (hx : 0 < x) : 0 < sinh x*cosh x - x := by
  have h := rising (f := fun y => sinh y*cosh y - y) hx (by fun_prop) (by
    intro y hy
    have hp := sinh_pos_iff.mpr hy.1
    exact ⟨_, ((hasDerivAt_sinh y).mul (hasDerivAt_cosh y)).sub (hasDerivAt_id' y),
      by nlinarith [cosh_sq_sub_sinh_sq y, sq_pos_of_pos hp]⟩)
  simpa using h

theorem sh_ratio {x y : ℝ} (hx : 0 < x) (hy : x < y) :
    sinh x / x < sinh y / y := by
  apply rising (f := fun t => sinh t / t) hy
  · exact fun t ht => ((hasDerivAt_sinh t).div (hasDerivAt_id' t)
      (hx.trans_le ht.1).ne').continuousAt.continuousWithinAt
  · intro t ht
    have hp := hx.trans ht.1
    refine ⟨_, (hasDerivAt_sinh t).div (hasDerivAt_id' t) hp.ne', ?_⟩
    apply div_pos _ (sq_pos_of_pos hp)
    nlinarith [sh_gap hp]

theorem coth_ratio {x y : ℝ} (hx : 0 < x) (hy : x < y) :
    x*cosh x / sinh x < y*cosh y / sinh y := by
  apply rising (f := fun t => t*cosh t / sinh t) hy
  · exact fun t ht => (((hasDerivAt_id' t).mul (hasDerivAt_cosh t)).div
      (hasDerivAt_sinh t) (sinh_pos_iff.mpr (hx.trans_le ht.1)).ne').continuousAt.continuousWithinAt
  · intro t ht
    have hp := hx.trans ht.1
    have hs := sinh_pos_iff.mpr hp
    refine ⟨_, ((hasDerivAt_id' t).mul (hasDerivAt_cosh t)).div (hasDerivAt_sinh t) hs.ne', ?_⟩
    apply div_pos _ (sq_pos_of_pos hs)
    change 0 < (1*cosh t + t*sinh t)*sinh t - t*cosh t*cosh t
    have hh := congrArg (fun z => t*z) (cosh_sq_sub_sinh_sq t)
    nlinarith [ch_gap hp]

def rad (j x : ℝ) := √(j^2+x^2)

theorem rad_zero {j : ℝ} (hj : 0 < j) : rad j 0 = j := by
  simp [rad, sqrt_sq hj.le]

theorem rad_lt {j : ℝ} (hj : 0 < j) (x : ℝ) : x < rad j x := by
  unfold rad
  exact lt_sqrt_of_sq_lt (by nlinarith)

theorem drad {j : ℝ} (hj : 0 < j) (x : ℝ) :
    HasDerivAt (rad j) (x/rad j x) x := by
  have hp : 0 < j^2+x^2 := by positivity
  unfold rad
  convert (((hasDerivAt_id' x).pow 2).const_add (j^2)).sqrt hp.ne' using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem sum_gap {j x : ℝ} (hj : 0 < j) (hx : 0 < x) :
    cosh x + cosh j < cosh (rad j x) + 1 := by
  have h := rising (f := fun t => cosh (rad j t)-cosh t) hx
    (fun t _ => ((drad hj t).cosh.sub (hasDerivAt_cosh t)).continuousAt.continuousWithinAt)
    (by
      intro t ht
      have hr := rad_lt hj t
      have hr' := ht.1.trans hr
      have e := (div_lt_div_iff₀ ht.1 hr').mp (sh_ratio ht.1 hr)
      refine ⟨_, (drad hj t).cosh.sub (hasDerivAt_cosh t), ?_⟩
      rw [sub_pos, ← mul_div_assoc, lt_div_iff₀ hr']
      linarith)
  rw [rad_zero hj, cosh_zero] at h
  linarith

theorem product_gap {j x : ℝ} (hj : 0 < j) (hx : 0 < x) :
    cosh (rad j x) < cosh x * cosh j := by
  have h := rising (f := fun t => -(cosh (rad j t)/cosh t)) hx
    (fun t _ => (((drad hj t).cosh.div (hasDerivAt_cosh t)
      (cosh_pos t).ne').neg).continuousAt.continuousWithinAt)
    (by
      intro t ht
      have hr := rad_lt hj t
      have hr' := ht.1.trans hr
      have e := (div_lt_div_iff₀ (sinh_pos_iff.mpr ht.1)
        (sinh_pos_iff.mpr hr')).mp (coth_ratio ht.1 hr)
      refine ⟨_, ((drad hj t).cosh.div (hasDerivAt_cosh t) (cosh_pos t).ne').neg, ?_⟩
      apply neg_pos.mpr
      apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (cosh_pos t))
      rw [sub_neg, ← mul_div_assoc, div_mul_eq_mul_div, div_lt_iff₀ hr']
      linarith)
  rw [rad_zero hj, cosh_zero, div_one, neg_lt_neg_iff, div_lt_iff₀ (cosh_pos x)] at h
  rwa [mul_comm]

def penalty (j x : ℝ) := cosh x*cosh j-cosh (rad j x)
def reward (j x : ℝ) := cosh (rad j x)^2-cosh j^2-cosh x^2+1

theorem strict_window {j x : ℝ} (hj : 0 < j) (hx : 0 < x) :
    0 < penalty j x ∧ 2*penalty j x < reward j x := by
  have g := sum_gap hj hx
  refine ⟨sub_pos.mpr (product_gap hj hx), ?_⟩
  unfold penalty reward
  nlinarith [sq_lt_sq' (by linarith [cosh_pos x, cosh_pos j, cosh_pos (rad j x)] :
    -(cosh (rad j x)+1) < cosh x+cosh j) g]

/-- h and l are the exponentials of the high and low half gaps.
The prime denotes the exponential of the negative half gap. -/
def bond (h l h' l' R z : ℝ) := h*l + 2*z*R + z^2*h'*l'

def gain (h l h' l' J R z : ℝ) :=
  (bond h l h' l' R z)^2 - bond h h h' h' J z * bond l l l' l' J z

theorem four_sites {h h' l l' : ℝ} (hh : h*h'=1) (hl : l*l'=1)
    (J R z : ℝ) :
    let X := (h*l'+h'*l)/2
    gain h l h' l' J R z =
      4*z^2*(R^2-J^2-X^2+1) - 4*(z*h*l + z^3*h'*l')*(X*J-R) := by
  dsimp
  have f : h*l*(h*l'+h'*l) = h^2+l^2 := by
    linear_combination h^2*hl+l^2*hh
  have g : h'*l'*(h*l'+h'*l) = h'^2+l'^2 := by
    linear_combination l'^2*hh+h'^2*hl
  have t : h*l*h'*l'=1 := by
    linear_combination l*l'*hh+hl
  unfold gain bond
  linear_combination 2*z*J*f + 2*z^3*J*g + 4*z^2*t

theorem exp_half_sum (a b : ℝ) :
    (exp a*exp (-b)+exp (-a)*exp b)/2 = cosh (a-b) := by
  rw [← exp_add, ← exp_add, cosh_eq]
  congr 2; ring_nf

theorem partition_gap (a b j μ : ℝ) :
    gain (exp a) (exp b) (exp (-a)) (exp (-b)) (cosh j)
      (cosh (rad j (a-b))) (exp μ) =
      4*(exp μ)^2*(reward j (a-b)-2*penalty j (a-b)*cosh (a+b-μ)) := by
  have h (x : ℝ) : exp x*exp (-x) = 1 := by rw [← exp_add]; simp
  rw [four_sites (h a) (h b)]
  rw [exp_half_sum]
  have q : exp μ*exp a*exp b+(exp μ)^3*exp (-a)*exp (-b) =
      (exp μ)^2*(2*cosh (a+b-μ)) := by
    rw [cosh_eq]
    have ht : (exp μ)^2*exp (a+b-μ)=exp μ*exp a*exp b := by
      rw [sq, ← exp_add, ← exp_add, ← exp_add, ← exp_add]; congr 1; ring
    have hs : (exp μ)^2*exp (-(a+b-μ))=(exp μ)^3*exp (-a)*exp (-b) := by
      rw [sq, pow_succ, sq, ← exp_add, ← exp_add, ← exp_add, ← exp_add, ← exp_add]; congr 1; ring
    linarith
  rw [q]
  unfold reward penalty
  ring

theorem reversal {a b j : ℝ} (hab : b < a) (hj : 0 < j) (μ : ℝ) :
    let A := penalty j (a-b)
    let B := reward j (a-b)
    1 < B/(2*A) ∧
    (0 < gain (exp a) (exp b) (exp (-a)) (exp (-b))
        (cosh j) (cosh (rad j (a-b))) (exp μ) ↔ cosh (a+b-μ) < B/(2*A)) := by
  obtain ⟨hp,hr⟩ := strict_window hj (sub_pos.mpr hab)
  have h : 0 < 2*penalty j (a-b) := by positivity
  dsimp only
  rw [partition_gap, mul_pos_iff_of_pos_left (by positivity : 0 < 4*(exp μ)^2),
    lt_div_iff₀ h, lt_div_iff₀ h]
  constructor
  · simpa
  · constructor <;> intro h' <;> linarith

/-- Center the excitation polynomial at one excitation per bond.
Each additional centered factor has coefficients 1,2v,1. -/
def place (v : ℝ) (f : ℤ → ℝ) (i : ℤ) :=
  f (i-1)+2*v*f i+f (i+1)

def empty (i : ℤ) : ℝ := if i = 0 then 1 else 0

structure Peak (f : ℤ → ℝ) : Prop where
  nn : ∀ i, 0 ≤ f i
  middle : 0 < f 0
  symm : ∀ i, f (-i) = f i
  fall : ∀ i, 0 ≤ i → f (i+1) ≤ f i

theorem empty_peak : Peak empty := by
  constructor
  · intro i; unfold empty; split <;> norm_num
  · simp [empty]
  · intro i; simp [empty]
  · intro i hi
    have ht : i+1 ≠ 0 := by omega
    simp [empty,ht]
    split <;> norm_num

theorem add_site {v : ℝ} {f : ℤ → ℝ} (hv : 1 ≤ v) (h : Peak f) :
    Peak (place v f) := by
  constructor
  · intro i; unfold place
    have hp : 0 < v := by linarith
    exact add_nonneg (add_nonneg (h.nn _) (mul_nonneg (by positivity) (h.nn _))) (h.nn _)
  · unfold place
    have hp : 0 < v := by linarith
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (h.nn _) (mul_pos (by positivity) h.middle)) (h.nn _)
  · intro i
    unfold place
    rw [show -i-1 = -(i+1) by omega, show -i+1 = -(i-1) by omega,
        h.symm, h.symm, h.symm]
    ring
  · intro i hi
    rcases hi.eq_or_lt with e|l
    · subst i
      have h₁ := h.fall 0 le_rfl
      have h₂ := h.fall 1 (by omega)
      have hs := h.symm 1
      unfold place
      norm_num at h₁ h₂ hs ⊢
      nlinarith
    · unfold place
      have ht := h.fall (i-1) (by omega)
      rw [sub_add_cancel] at ht
      exact add_le_add (add_le_add (by simpa using ht)
        (mul_le_mul_of_nonneg_left (h.fall i hi) (by linarith))) (h.fall _ (by omega))

def rest (L : List ℝ) : ℤ → ℝ :=
  L.foldr place empty

theorem central (L : List ℝ) (hv : ∀ a ∈ L, 1 ≤ a) : Peak (rest L) := by
  induction L with
  | nil => exact empty_peak
  | cons a L ih =>
    exact add_site (hv a (by simp)) (ih (fun b hb => hv b (by simp [hb])))

def quad (v w : ℝ) := 1+2*v*w+w^2

theorem paired_factor (j x w : ℝ) :
    quad (cosh (j+x)) w * quad (cosh (j-x)) w =
    1+4*cosh j*cosh x*(w+w^3)+(4*(cosh j)^2+4*(cosh x)^2-2)*w^2+w^4 := by
  unfold quad
  rw [cosh_add, cosh_sub]
  have hh (a : ℝ) : sinh a^2 = cosh a^2-1 := by linarith [cosh_sq_sub_sinh_sq a]
  ring_nf
  rw [hh j, hh x]
  ring

theorem swap_polynomial (j x w : ℝ) :
    (quad (cosh (rad j x)) w)^2-quad (cosh (j+x)) w*quad (cosh (j-x)) w =
    4*(reward j x*w^2-penalty j x*(w+w^3)) := by
  rw [paired_factor]
  unfold quad penalty reward; ring

theorem half_filling {j x : ℝ} (hj : 0 < j) (hx : 0 < x)
    (L : List ℝ) (hv : ∀ v ∈ L, 1 ≤ v) :
    0 < 4*(reward j x*rest L 0 - penalty j x*(rest L (-1)+rest L 1)) := by
  obtain ⟨ha,hb⟩ := strict_window hj hx
  have h := central L hv
  have hu : rest L 1 ≤ rest L 0 := by simpa using h.fall 0 le_rfl
  rw [h.symm 1]
  nlinarith [mul_lt_mul_of_pos_right hb h.middle, mul_le_mul_of_nonneg_left hu ha.le]

theorem single_excitation {j x : ℝ} (hj : 0 < j) (hx : 0 < x) :
    -4*penalty j x < 0 := by linarith [(strict_window hj hx).1]

/-- A bound uniform in the rest of a finite matching. The center weight
of the two old pairs may use the next two coefficients of the rest. -/
theorem ratio_floor {j x m d c v : ℝ} (hj : 0 < j) (hx : 0 < x)
    (hm : 0 < m) (hv : v ≤ c)
    (hold : m ≤ 4*(cosh x+cosh j)^2*c)
    (hd : d = 4*(reward j x*c-penalty j x*(v+v))) :
    ((1+cosh (rad j x))/(cosh x+cosh j))^2 ≤ (m+d)/m := by
  have ha := (strict_window hj hx).1
  have hb := (strict_window hj hx).2
  have h₀ : 0 < cosh x+cosh j := add_pos (cosh_pos x) (cosh_pos j)
  have h₁ : 0 < reward j x-2*penalty j x := by linarith
  have h₂ : 4*(reward j x-2*penalty j x)*c ≤ d := by
    nlinarith [mul_le_mul_of_nonneg_left hv ha.le]
  have hid : (1+cosh (rad j x))^2 = (cosh x+cosh j)^2 +
      (reward j x-2*penalty j x) := by unfold reward penalty; ring
  rw [div_pow, hid, div_le_div_iff₀ (sq_pos_of_pos h₀) hm]
  linarith only [mul_le_mul_of_nonneg_left hold h₁.le,
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg (cosh x+cosh j))]

/-- A matching with K cross edges has (n-K)^2/2 switches up and
K(K-1)/2 switches down. Double counting gives the supplied comparison. -/
theorem bulk_bound {n m v t : ℝ} (hm : 0 ≤ m) (hl : m ≤ n) (hv : 0 ≤ v)
    (ht : 1 < t) (hn : 2 ≤ n)
    (h : t^2*((n-m)^2+v) ≤ m^2-m+v) :
    t/(1+t) < m/n ∧ n^2/(2*n-1) < m := by
  have h₀ : 0 < n := by linarith
  have h₁ : 0 < t := by linarith
  have h₂ : 1 < t^2 := by nlinarith
  have h₃ : t^2*(n-m)^2 ≤ m^2-m := by
    linarith [mul_le_mul_of_nonneg_right h₂.le hv]
  have h₄ : 0 < m := by
    by_contra! he
    have e : m = 0 := by linarith
    rw [e,sub_zero] at h₃
    linarith [mul_pos (sq_pos_of_pos h₁) (sq_pos_of_pos h₀)]
  have h₅ : t*(n-m) < m := by
    by_contra! h'
    have h'' := pow_le_pow_left₀ hm h' 2
    rw [mul_pow] at h''
    linarith
  rw [div_lt_div_iff₀ (by linarith : 0 < 1+t) h₀,
    div_lt_iff₀ (by linarith : 0 < 2*n-1)]
  constructor
  · linarith
  · rcases hl.eq_or_lt with e|e
    · rw [e] at h₃ ⊢
      nlinarith
    · nlinarith [mul_lt_mul_of_pos_right h₂ (sq_pos_of_ne_zero (sub_ne_zero.mpr e.ne'))]

theorem dilute_bound {n m v : ℝ} (hn : 2 ≤ n)
    (h : m^2-m+v < (n-m)^2+v) : m < n^2/(2*n-1) := by
  rw [lt_div_iff₀ (by linarith : 0 < 2*n-1)]; nlinarith

theorem average_identity {ι : Type*} (s : Finset ι) (K p : ι → ℝ)
    (n m v : ℝ) (ht : ∑ i ∈ s, p i = 1)
    (h₁ : ∑ i ∈ s, p i*K i = m) (h₂ : ∑ i ∈ s, p i*(K i)^2 = m^2+v) :
    (∑ i ∈ s, p i*(n-K i)^2) = (n-m)^2+v ∧
    (∑ i ∈ s, p i*(K i*(K i-1))) = m^2-m+v := by
  have hA (i : ι) : p i*(n-K i)^2 = p i*n^2-2*n*(p i*K i)+p i*(K i)^2 := by ring
  have hB (i : ι) : p i*(K i*(K i-1)) = p i*(K i)^2-p i*K i := by ring
  simp_rw [hA, hB, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, ht, h₁, h₂]
  constructor <;> ring

theorem example_sizes : cosh 4 < 27.5 ∧ 141 < cosh (rad 4 4) := by
  have hm : exp 4 < 54.8 := by
    have h := pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos 1).le (by norm_num : (4:ℕ) ≠ 0)
    have e : exp 4 = exp 1 ^ 4 := by
      simp
    rw [e]
    exact h.trans (by norm_num)
  have hl : 5 < exp 4 := by linarith [quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  have hx : cosh 4 < 27.5 := by
    rw [cosh_eq, exp_neg]
    have h : (exp 4)⁻¹ < 1/5 := by rw [inv_eq_one_div]; exact one_div_lt_one_div_of_lt (by norm_num) hl
    linarith
  have hr : 5.65 < rad 4 4 := by
    apply lt_sqrt_of_sq_lt; norm_num
  have hb : 282 < exp 5.65 := by
    have h := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 5.65) 13
    norm_num [sum_range_succ, Nat.factorial] at h
    linarith
  have hR : 141 < cosh (rad 4 4) := by
    rw [cosh_eq]
    linarith [hb.trans (exp_lt_exp.mpr hr),exp_pos (-(rad 4 4))]
  exact ⟨hx,hR⟩

theorem example_contrast :
    18/7 < (1+cosh (rad 4 4))/(cosh 4+cosh 4) := by
  rw [lt_div_iff₀ (add_pos (cosh_pos _) (cosh_pos _))]
  linarith [example_sizes.1, example_sizes.2]

theorem seventy_two {n m v : ℝ} (hm : 0 ≤ m) (hl : m ≤ n) (hv : 0 ≤ v)
    (hn : 2 ≤ n)
    (h : ((1+cosh (rad 4 4))/(cosh 4+cosh 4))^2*((n-m)^2+v) ≤ m^2-m+v) :
    72/100 < m/n := by
  have he := example_contrast
  have ht := bulk_bound hm hl hv (by linarith only [he] :
    1 < (1+cosh (rad 4 4))/(cosh 4+cosh 4)) hn h
  apply lt_trans _ ht.1
  rw [lt_div_iff₀ (by linarith only [he] : 0 < 1+(1+cosh (rad 4 4))/(cosh 4+cosh 4))]
  linarith only [he]

/-- An off-diagonal matrix element of a single mixed pair changes
free energy level. Taking the reverse element on a second pair
exactly cancels that energy difference. -/
theorem four_gap {x : ℝ} (hx : 0 < x) :
    x ≠ -x ∧ x+(-x) = -x+x ∧ x+x ≠ -x + -x := by
  exact ⟨by linarith, by ring, by linarith⟩

def path : Fin 4 → Bool := ![true, false, false, true]
def opposite (i : Fin 4) := !(path i)

def correction (z : ℂ) (u v : Fin 4 → Bool) : ℂ :=
  if (u=path ∧ v=opposite) ∨ (u=opposite ∧ v=path) then z else 0

theorem erased_entry (z : ℂ) (u v : Fin 4 → Bool) (i : Fin 4) (h : u i = v i) :
    correction z u v = 0 := by
  unfold correction
  split
  · rename_i bad
    rcases bad with (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> unfold opposite at h <;>
      cases h' : path i <;> simp [h'] at h
  · rfl

theorem partial_trace (z : ℂ) (u v : Fin 4 → Bool) (i : Fin 4) :
    ∑ b : Bool, correction z (Function.update u i b) (Function.update v i b) = 0 := by
  apply sum_eq_zero
  intro b _
  exact erased_entry _ _ _ i (by simp)

theorem joint_entry (z : ℂ) :
    correction z path opposite + correction z opposite path = 2*z := by
  simp [correction, two_mul]

theorem positive_signal {j x : ℝ} (hj : 0 < j) (hx : 0 < x) :
    0 < 2*(j*sinh (rad j x)/rad j x)^2/(4*cosh (rad j x)^2+2) := by
  have ht := hx.trans (rad_lt hj x)
  have hp := sinh_pos_iff.mpr ht
  positivity

/-- Centered coefficient of the two old bonds times the rest. -/
def old (j x : ℝ) (f : ℤ → ℝ) :=
  2*f 2 + 8*cosh j*cosh x*f 1 + (4*(cosh j)^2+4*(cosh x)^2-2)*f 0

def fresh (j x : ℝ) (f : ℤ → ℝ) :=
  2*f 2 + 8*cosh (rad j x)*f 1 + (4*(cosh (rad j x))^2+2)*f 0

theorem uniform_swap {j x : ℝ} (hj : 0 < j) (hx : 0 < x)
    (L : List ℝ) (hv : ∀ v ∈ L, 1 ≤ v) :
    0 < old j x (rest L) ∧
    ((1+cosh (rad j x))/(cosh x+cosh j))^2 ≤ fresh j x (rest L)/old j x (rest L) := by
  have h := central L hv
  have h₁ : rest L 1 ≤ rest L 0 := by simpa using h.fall 0 le_rfl
  have h₂ : rest L 2 ≤ rest L 0 := by
    have h' : rest L 2 ≤ rest L 1 := by simpa using h.fall 1 (by norm_num)
    exact h'.trans h₁
  have hp : 0 < 4*(cosh j)^2+4*(cosh x)^2-2 := by
    nlinarith [one_le_cosh x, sq_nonneg (cosh j)]
  have hh : 0 < 8*cosh j*cosh x := by
    have hj' := cosh_pos j
    have hx' := cosh_pos x
    positivity
  have hm : 0 < old j x (rest L) :=
    add_pos_of_nonneg_of_pos (add_nonneg (by linarith [h.nn 2])
      (mul_nonneg hh.le (h.nn 1))) (mul_pos hp h.middle)
  have hol : old j x (rest L) ≤ 4*(cosh x+cosh j)^2 * rest L 0 := by
    unfold old
    linarith only [h₂, mul_le_mul_of_nonneg_left h₁ hh.le]
  have hδ : fresh j x (rest L) - old j x (rest L) =
      4*(reward j x*rest L 0-penalty j x*(rest L 1+rest L 1)) := by
    unfold old fresh penalty reward; ring
  have hq := ratio_floor hj hx hm h₁ hol hδ
  rw [add_sub_cancel] at hq
  exact ⟨hm,hq⟩

/-- Draw two different edges uniformly. If the mixed edge count has
mean m and variance v, this is their probability of both being mixed. -/
theorem sample_two {n m v : ℝ} (hn : 2 ≤ n) (hv : 0 ≤ v) (hm : 72/100 < m/n) :
    3168/10000 < (m^2-m+v)/(n*(n-1)) := by
  have hp : 0 < n := by linarith
  rw [lt_div_iff₀ hp] at hm
  rw [lt_div_iff₀ (mul_pos hp (by linarith : 0 < n-1))]
  have h : 0 < (m-72/100*n)*(m+72/100*n-1) := mul_pos (by linarith) (by linarith)
  nlinarith [mul_nonneg hp.le (show 0 ≤ n-2 by linarith)]

theorem fresh_bound {R c v w : ℝ} (hr : 0 < R) (hc : 0 < c)
    (hv : v ≤ c) (hw : w ≤ c) (hv' : 0 ≤ v) (hw' : 0 ≤ w) :
    0 < 2*w+8*R*v+(4*R^2+2)*c ∧
      2*w+8*R*v+(4*R^2+2)*c ≤ 4*(1+R)^2*c := by
  constructor
  · positivity
  · linarith only [hw, mul_le_mul_of_nonneg_left hv hr.le]

theorem four_signal_floor {R c d : ℝ} (hr : 141 < R) (hc : 0 < c) (hd : 0 < d)
    (hu : d ≤ 4*(1+R)^2*c) :
    246/1000 < (R^2-1)*c/d := by
  rw [lt_div_iff₀ hd]
  have hs : 246/1000*(4*(1+R)^2) < R^2-1 := by
    nlinarith [mul_pos (show 0 < R+1 by linarith) (show 0 < R-124 by linarith)]
  linarith only [hu, mul_lt_mul_of_pos_right hs hc]

theorem aggregate_floor {p z : ℝ}
    (hp : 3168/10000 < p) (hz : 246/1000 ≤ z) : 77/1000 < p*z := by
  have h := mul_le_mul_of_nonneg_left hz (show 0 ≤ p by linarith)
  linarith

theorem robust_commutator (x y v : ℝ) :
    (x-y)*v - v*(-x+y) = 2*(x-y)*v := by ring

/-- Reservoir fixed at μ = twice the high half-gap. The sign depends
only on the difference of the two half-gaps. -/
def bias (x : ℝ) := reward 4 x - 2*penalty 4 x*cosh x

theorem bias_form (x : ℝ) :
    bias x = (cosh (rad 4 x)+cosh x)^2 -
      (cosh 4+1)*(cosh 4+2*(cosh x)^2-1) := by
  unfold bias reward penalty
  ring

theorem fixed_bath (a b : ℝ) :
    gain (exp a) (exp b) (exp (-a)) (exp (-b)) (cosh 4)
      (cosh (rad 4 (a-b))) (exp (2*a)) = 4*(exp (2*a))^2*bias (a-b) := by
  rw [partition_gap, show a+b-2*a = -(a-b) by ring, cosh_neg]
  rfl

theorem moderate_shift : 0 < bias 3 := by
  have e3 : exp 3 = exp 1 ^ 3 := by simp
  have e5 : exp 5 = exp 1 ^ 5 := by simp
  have a : 20 < exp 3 := by
    rw [e3]
    exact lt_trans (by norm_num) (pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num)
      (by norm_num : (3:ℕ) ≠ 0))
  have b : exp 3 < 20.2 := by
    rw [e3]
    exact lt_trans (pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos 1).le
      (by norm_num : (3:ℕ) ≠ 0)) (by norm_num)
  have c : 148 < exp 5 := by
    rw [e5]
    exact lt_trans (by norm_num) (pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num)
      (by norm_num : (5:ℕ) ≠ 0))
  have d : exp (-3) < 1/20 := by
    rw [exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) a
  have h : 10 < cosh 3 ∧ cosh 3 < 10.2 := by
    rw [cosh_eq]; constructor <;> linarith [exp_pos (-3)]
  have p : rad 4 3 = 5 := by unfold rad; norm_num
  have u : 74 < cosh (rad 4 3) := by
    rw [p, cosh_eq]
    linarith [exp_pos (-5)]
  rw [bias_form, sub_pos]
  have hh : cosh 4 + 2*cosh 3^2-1 < 235 := by
    nlinarith [example_sizes.1, h.1, h.2]
  have h₁ : (cosh 4+1)*(cosh 4+2*cosh 3^2-1) < 28.5*235 :=
    mul_lt_mul_of_pos_left hh (by linarith [cosh_pos 4]) |>.trans
      (mul_lt_mul_of_pos_right (by linarith [example_sizes.1]) (by norm_num))
  nlinarith [h.1]

theorem large_shift {x : ℝ} (hx : 4 ≤ x) : bias x < 0 := by
  have e : exp 4 = exp 1 ^ 4 := by simp
  have h : 50 < exp 4 := by
    rw [e]
    exact lt_trans (by norm_num) (pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num)
      (by norm_num : (4:ℕ) ≠ 0))
  have h₀ : 25 < cosh 4 := by rw [cosh_eq]; linarith [exp_pos (-4)]
  have h₁ : rad 4 x < x+1.7 := by
    unfold rad
    exact sqrt_lt' (by linarith) |>.mpr (by nlinarith)
  have h₂ : exp 2 < 7.4 := by
    rw [show exp 2 = exp 1 ^ 2 by simp]
    exact lt_trans (pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos 1).le
      (by norm_num : (2:ℕ) ≠ 0)) (by norm_num)
  have h₃ : exp 1.7 < 6 := by
    have g : exp 1.7 * exp 0.3 = exp 2 := by rw [← exp_add]; norm_num
    nlinarith [add_one_le_exp (0.3:ℝ), exp_pos 1.7]
  have h₄ : cosh (rad 4 x) < 6*cosh x := by
    have k := exp_lt_exp.mpr h₁
    rw [exp_add] at k
    rw [cosh_eq, cosh_eq]
    have m := exp_lt_exp.mpr (neg_lt_neg (rad_lt (by norm_num : (0:ℝ)<4) x))
    linarith [mul_lt_mul_of_pos_left h₃ (exp_pos x), exp_pos (-x)]
  rw [bias_form, sub_neg]
  have k : (cosh (rad 4 x)+cosh x)^2 < (7*cosh x)^2 := by
    apply pow_lt_pow_left₀ _ (by positivity) (by norm_num)
    linarith
  nlinarith [mul_nonneg (show 0 ≤ cosh 4-25 by linarith) (sq_nonneg (cosh x))]

/-- A strict logarithmic-derivative comparison for the radial response. -/
def phi (x : ℝ) := (x*cosh x - sinh x)/(x^2*sinh x)

set_option maxHeartbeats 500000 in
theorem curvature {x : ℝ} (hx : 0 < x) :
    0 < x^2+x*sinh x*cosh x-2*sinh x^2 := by
  let f := fun t : ℝ => 3*t + 2*t*sinh t^2 - 3*sinh t*cosh t
  have h (t : ℝ) (ht : 0 < t) : 0 < f t := by
    have g := rising (f := f) ht (by unfold f; fun_prop) (by
      intro y hy
      have d := hasDerivAt_sinh y
      have e := hasDerivAt_cosh y
      have a := hasDerivAt_id' y
      refine ⟨_, (((a.const_mul 3).add ((a.const_mul 2).mul (d.pow 2))).sub
        ((d.const_mul 3).mul e)), ?_⟩
      norm_num
      linarith only [cosh_sq_sub_sinh_sq y, mul_pos (sinh_pos_iff.mpr hy.1) (sh_gap hy.1)])
    simpa [f] using g
  have g := rising (f := fun t => t^2 + t*sinh t*cosh t - 2*sinh t^2) hx (by fun_prop) (by
    intro y hy
    have d := hasDerivAt_sinh y
    have e := hasDerivAt_cosh y
    have a := hasDerivAt_id' y
    refine ⟨_, (((a.pow 2).add (((a.mul d).mul e))).sub ((d.pow 2).const_mul 2)), ?_⟩
    have k := h y hy.1
    unfold f at k
    norm_num
    linarith only [k, congrArg (fun z => y*z) (cosh_sq_sub_sinh_sq y)])
  simpa using g

theorem phi_fall {x y : ℝ} (hx : 0 < x) (hy : x < y) : phi y < phi x := by
  have d (t : ℝ) (ht : 0 < t) :
      ∃ v : ℝ, HasDerivAt (fun t => -phi t) v t ∧ 0 < v := by
    have a := hasDerivAt_id' t
    have b := hasDerivAt_sinh t
    have c := hasDerivAt_cosh t
    have s := sinh_pos_iff.mpr ht
    refine ⟨_, ((((a.mul c).sub b).div ((a.pow 2).mul b) (mul_pos (sq_pos_of_pos ht) s).ne').neg), ?_⟩
    apply neg_pos.mpr
    apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (mul_pos (sq_pos_of_pos ht) s))
    norm_num
    linarith only [mul_pos ht (curvature ht), congrArg (fun z => t^3*z) (cosh_sq_sub_sinh_sq t)]
  apply neg_lt_neg_iff.mp
  exact rising (f := fun t => -phi t) hy
    (fun t h => (d t (hx.trans_le h.1)).choose_spec.1.continuousAt.continuousWithinAt)
    (fun t h => d t (hx.trans h.1))

def amp (t : ℝ) := sinh t/t

theorem damp {t : ℝ} (ht : 0 < t) :
    HasDerivAt amp (amp t*t*phi t) t := by
  have h := (hasDerivAt_sinh t).div (hasDerivAt_id' t) ht.ne'
  have s := sinh_pos_iff.mpr ht
  convert h using 1 <;> try rfl
  unfold amp phi
  field_simp

theorem amp_fall {j x y : ℝ} (hj : 0 < j) (hx : 0 < x) (hy : x < y) :
    amp (rad j y)/amp y < amp (rad j x)/amp x := by
  have h (t : ℝ) (ht : 0 < t) : ∃ v : ℝ,
      HasDerivAt (fun t => -(amp (rad j t)/amp t)) v t ∧ 0 < v := by
    have hr := rad_lt hj t
    have hp := ht.trans hr
    have a : 0 < amp t := div_pos (sinh_pos_iff.mpr ht) ht
    have b : 0 < amp (rad j t) := div_pos (sinh_pos_iff.mpr hp) hp
    have c : HasDerivAt (fun z => amp (rad j z)) (amp (rad j t)*t*phi (rad j t)) t := by
      convert (damp hp).comp t (drad hj t) using 1 <;> try rfl
      field_simp
    refine ⟨_, (c.div (damp ht) a.ne').neg, ?_⟩
    apply neg_pos.mpr
    apply div_neg_of_neg_of_pos _ (by positivity)
    linarith only [mul_lt_mul_of_pos_left (phi_fall ht hr) (show 0 < amp t*amp (rad j t)*t by positivity)]
  exact neg_lt_neg_iff.mp (rising (f := fun t => -(amp (rad j t)/amp t)) hy
    (fun t h' => (h t (hx.trans_le h'.1)).choose_spec.1.continuousAt.continuousWithinAt)
    (fun t h' => h t (hx.trans h'.1)))

theorem cosh_fall {j x y : ℝ} (hj : 0 < j) (hx : 0 < x) (hy : x < y) :
    cosh (rad j y)/cosh y < cosh (rad j x)/cosh x := by
  apply neg_lt_neg_iff.mp
  apply rising (f := fun t => -(cosh (rad j t)/cosh t)) hy
  · exact fun t _ => (((drad hj t).cosh.div (hasDerivAt_cosh t)
      (cosh_pos t).ne').neg).continuousAt.continuousWithinAt
  · intro t ht
    have hr := rad_lt hj t
    have hp := hx.trans ht.1
    have hr' := hp.trans hr
    have e := (div_lt_div_iff₀ (sinh_pos_iff.mpr hp)
      (sinh_pos_iff.mpr hr')).mp (coth_ratio hp hr)
    refine ⟨_, ((drad hj t).cosh.div (hasDerivAt_cosh t) (cosh_pos t).ne').neg, ?_⟩
    apply neg_pos.mpr
    apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (cosh_pos t))
    rw [sub_neg, ← mul_div_assoc, div_mul_eq_mul_div, div_lt_iff₀ hr']
    linarith

def slope (j x : ℝ) :=
  (1+cosh (rad j x)/cosh x)*(1+amp (rad j x)/amp x)-2*(cosh j+1)

theorem slope_fall {j x y : ℝ} (hj : 0 < j) (hx : 0 < x) (hy : x < y) :
    slope j y < slope j x := by
  have h := hx.trans hy
  have r := h.trans (rad_lt hj y)
  have s : 0 < amp (rad j y) := div_pos (sinh_pos_iff.mpr r) r
  have t : 0 < amp y := div_pos (sinh_pos_iff.mpr h) h
  unfold slope
  have p : 1+cosh (rad j y)/cosh y < 1+cosh (rad j x)/cosh x := by
    linarith only [cosh_fall hj hx hy]
  have q : 1+amp (rad j y)/amp y < 1+amp (rad j x)/amp x := by
    linarith only [amp_fall hj hx hy]
  linarith only [mul_lt_mul_of_pos_right p (by positivity : 0 < 1+amp (rad j y)/amp y),
    mul_lt_mul_of_pos_left q (by positivity : 0 < 1+cosh (rad j x)/cosh x)]

theorem dbias {x : ℝ} (hx : 0 < x) :
    HasDerivAt bias (2*cosh x*sinh x*slope 4 x) x := by
  have h := (drad (by norm_num : (0:ℝ) < 4) x).cosh
  have e := hasDerivAt_cosh x
  have d := ((h.add e).pow 2).sub
    ((((e.pow 2).const_mul 2).const_add (cosh 4) |>.sub_const 1).const_mul (cosh 4+1))
  have s := sinh_pos_iff.mpr hx
  have c := cosh_pos x
  have r := hx.trans (rad_lt (by norm_num : (0:ℝ)<4) x)
  rw [show bias = fun t => (cosh (rad 4 t)+cosh t)^2 -
      (cosh 4+1)*(cosh 4+2*(cosh t)^2-1) from funext bias_form]
  convert d using 1
  unfold slope amp
  norm_num
  field_simp
  ring

theorem cont_bias : Continuous bias := by
  unfold bias reward penalty rad
  fun_prop

theorem past_crossing {x y : ℝ} (hx : 0 < x) (hy : x < y) (h : bias x ≤ 0) :
    bias y < 0 := by
  obtain ⟨u,hu,d⟩ := exists_deriv_eq_slope bias hx cont_bias.continuousOn
    (fun z hz => (dbias hz.1).differentiableAt.differentiableWithinAt)
  have g : bias 0 = 0 := by
    unfold bias reward penalty
    rw [rad_zero (by norm_num : (0:ℝ) < 4), cosh_zero]
    ring
  rw [(dbias hu.1).deriv, g, sub_zero, sub_zero] at d
  have t : slope 4 u ≤ 0 := nonpos_of_mul_nonpos_right
    (d.le.trans (div_nonpos_of_nonpos_of_nonneg h hx.le))
    (mul_pos (mul_pos (by norm_num) (cosh_pos _)) (sinh_pos_iff.mpr hu.1))
  have f := rising (f := fun z => -bias z) hy cont_bias.neg.continuousOn (by
    intro z hz
    have hp := hx.trans hz.1
    have m := (slope_fall (by norm_num : (0:ℝ)<4) hu.1 (hu.2.trans hz.1)).trans_le t
    exact ⟨_, (dbias hp).neg, neg_pos.mpr (mul_neg_of_pos_of_neg
      (mul_pos (mul_pos (by norm_num) (cosh_pos _)) (sinh_pos_iff.mpr hp)) m)⟩)
  exact (neg_lt_neg_iff.mp f).trans_le h

theorem crossing :
    ∃ c : ℝ, 3 < c ∧ c < 4 ∧ bias c = 0 ∧
      (∀ x : ℝ, 0 < x → x < c → 0 < bias x) ∧
      (∀ x : ℝ, c < x → bias x < 0) := by
  have hi := large_shift (x := 4) le_rfl
  obtain ⟨c, hc, h⟩ := intermediate_value_Icc' (by norm_num : (3:ℝ) ≤ 4)
    cont_bias.continuousOn (show (0:ℝ) ∈ Set.Icc (bias 4) (bias 3) from
      ⟨hi.le, moderate_shift.le⟩)
  have l : 3 < c := lt_of_le_of_ne hc.1 (by
    intro z; rw [← z] at h; exact moderate_shift.ne' h)
  have r : c < 4 := lt_of_le_of_ne hc.2 (by
    intro z; rw [z] at h; exact hi.ne h)
  refine ⟨c,l,r,h,?_,fun _ hy => past_crossing (by linarith) hy h.le⟩
  intro x hx hy
  exact lt_of_not_ge (fun e => (past_crossing hx hy e).ne h)

end
end ClockPairing
#print axioms ClockPairing.zero_momentum
#print axioms ClockPairing.hidden_cancels
#print axioms ClockPairing.common_sum
#print axioms ClockPairing.exchange_square
#print axioms ClockPairing.commutes_iff
#print axioms ClockPairing.rising
#print axioms ClockPairing.sh_gap
#print axioms ClockPairing.ch_gap
#print axioms ClockPairing.sh_ratio
#print axioms ClockPairing.coth_ratio
#print axioms ClockPairing.rad_zero
#print axioms ClockPairing.rad_lt
#print axioms ClockPairing.drad
#print axioms ClockPairing.sum_gap
#print axioms ClockPairing.product_gap
#print axioms ClockPairing.strict_window
#print axioms ClockPairing.four_sites
#print axioms ClockPairing.exp_half_sum
#print axioms ClockPairing.partition_gap
#print axioms ClockPairing.reversal
#print axioms ClockPairing.empty_peak
#print axioms ClockPairing.add_site
#print axioms ClockPairing.central
#print axioms ClockPairing.paired_factor
#print axioms ClockPairing.swap_polynomial
#print axioms ClockPairing.half_filling
#print axioms ClockPairing.single_excitation
#print axioms ClockPairing.ratio_floor
#print axioms ClockPairing.bulk_bound
#print axioms ClockPairing.dilute_bound
#print axioms ClockPairing.average_identity
#print axioms ClockPairing.example_sizes
#print axioms ClockPairing.example_contrast
#print axioms ClockPairing.seventy_two
#print axioms ClockPairing.four_gap
#print axioms ClockPairing.erased_entry
#print axioms ClockPairing.partial_trace
#print axioms ClockPairing.joint_entry
#print axioms ClockPairing.positive_signal
#print axioms ClockPairing.uniform_swap
#print axioms ClockPairing.sample_two
#print axioms ClockPairing.fresh_bound
#print axioms ClockPairing.four_signal_floor
#print axioms ClockPairing.aggregate_floor
#print axioms ClockPairing.robust_commutator
#print axioms ClockPairing.bias_form
#print axioms ClockPairing.fixed_bath
#print axioms ClockPairing.moderate_shift
#print axioms ClockPairing.large_shift
#print axioms ClockPairing.curvature
#print axioms ClockPairing.phi_fall
#print axioms ClockPairing.damp
#print axioms ClockPairing.amp_fall
#print axioms ClockPairing.cosh_fall
#print axioms ClockPairing.slope_fall
#print axioms ClockPairing.dbias
#print axioms ClockPairing.cont_bias
#print axioms ClockPairing.past_crossing
#print axioms ClockPairing.crossing
