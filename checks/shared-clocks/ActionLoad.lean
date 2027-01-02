import ActionQuery

namespace ActionLoad
open ActionQuery

-- Precommitted current u, source voltage 2s and series resistance one.
noncomputable def power (s u : ℝ) := u*(2*s-u)
noncomputable def gross (s a b : ℝ) := (power s a + power (-s) b)/2

theorem loss (s a b : ℝ) :
    s^2 - gross s a b = (s-(a-b)/2)^2 + ((a+b)/2)^2 := by
  unfold gross power
  ring

theorem output {X : Type} [PseudoMetricSpace X] {n : ℕ} {f : ℝ → X}
    (h : Reach n f) (out : X → ℝ) (ho : ∀ a b, |out a-out b| ≤ dist a b)
    (δ : ℝ) (hd : 0 < δ) :
    (out (f δ)-out (f (-δ)))/2 ≤ n*δ := by
  have hh := (ho _ _).trans (sensitivity h δ (-δ))
  rw [abs_of_pos (by linarith : 0 < δ - -δ)] at hh
  linarith [(abs_le.mp hh).2]

theorem shortfall (s a b δ : ℝ) (n : ℕ) (h : (a-b)/2 ≤ n*δ)
    (hs : n*δ ≤ s) : gross s a b ≤ s^2 - (s-n*δ)^2 := by
  nlinarith [loss s a b, sq_nonneg ((a+b)/2),
    sq_le_sq₀ (sub_nonneg.mpr hs) (sub_nonneg.mpr (h.trans hs)) |>.mpr
      (show s-n*δ ≤ s-(a-b)/2 by linarith)]

theorem attain (s δ : ℝ) (n : ℕ) (hd : 0 < δ) (hs : 0 ≤ s) (hn : 0 < n) :
    ∃ f : ℝ → ℝ, Reach n f ∧
      gross s (f δ) (f (-δ)) = s^2 - (s-min s (n*δ))^2 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  let t := min s (n*δ)
  have ht : 0 ≤ t := le_min hs (by positivity)
  have he : t ≤ n*δ := min_le_right _ _
  refine ⟨_, turns (t/(n*δ)) (by rw [abs_div, abs_of_nonneg ht,
    abs_of_pos (by positivity : 0 < (n:ℝ)*δ), div_le_one (by positivity)]; exact he) n, ?_⟩
  change gross s _ _ = s^2 - (s-t)^2
  unfold gross power
  field_simp
  ring

-- p = l+1 calls suffice. d is the last unfilled current gap after l calls.
theorem fewer (s a b δ c d : ℝ) (l n : ℕ) (hn : n ≤ l)
    (h : (a-b)/2 ≤ n*δ) (eq : s = l*δ + d)
    (hd : 0 < d) (hu : d ≤ δ) (hc : c < d^2) :
    gross s a b - n*c < s^2 - ((l:ℝ)+1)*c := by
  have hn' : (n:ℝ) ≤ l := by exact_mod_cast hn
  let q := (l:ℝ)-n
  have hq : 0 ≤ q := sub_nonneg.mpr hn'
  have ht : (q+1)*d ≤ s-n*δ := by
    dsimp [q] at *
    nlinarith [mul_le_mul_of_nonneg_left hu hq]
  have hh : (q+1)*c < (s-n*δ)^2 := by
    calc
      _ < (q+1)*d^2 := mul_lt_mul_of_pos_left hc (by positivity)
      _ ≤ ((q+1)*d)^2 := by nlinarith [mul_nonneg hq (sq_nonneg d), sq_nonneg (q*d)]
      _ ≤ _ := by gcongr
  have he := shortfall s a b δ n h (by linarith [show 0 < (q+1)*d by positivity])
  dsimp [q] at hh
  linarith

theorem more (s a b c : ℝ) (p n : ℕ) (h : p < n) (hc : 0 < c) :
    gross s a b - n*c < s^2 - p*c := by
  have ht : (p:ℝ) < n := by exact_mod_cast h
  linarith [loss s a b, sq_nonneg (s-(a-b)/2), sq_nonneg ((a+b)/2),
    mul_lt_mul_of_pos_right ht hc]

theorem conflict (s d c p : ℝ) (hp : 1 < p) :
    (s^2 - p*c > s^2-d^2-(p-1)*c ∧ (s^2-d^2)/p > s^2/p-c)
      ↔ d^2/p < c ∧ c < d^2 := by
  have ht : 0 < p := by linarith
  rw [div_lt_iff₀ ht]
  have he : (s^2-d^2)/p > s^2/p-c ↔ d^2 < c*p := by
    rw [gt_iff_lt, lt_div_iff₀ ht, sub_mul, div_mul_cancel₀ _ ht.ne']
    constructor <;> intro h <;> linarith
  rw [he]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

-- A pooled fraction w distributes net group output equally. For the rest,
-- each member receives its share of gross revenue and pays its own cost.
theorem pooling (s d c p w : ℝ) (hp : 1 < p) (hc : 0 < c) :
    w*((s^2-d^2-(p-1)*c)/p) + (1-w)*((s^2-d^2)/p) < s^2/p-c ↔
      (p*c-d^2)/((p-1)*c) < w := by
  have ht : 0 < p := by linarith
  rw [div_lt_iff₀ (mul_pos (sub_pos.mpr hp) hc), ← mul_div_assoc,
    ← mul_div_assoc, ← add_div, div_lt_iff₀ ht, sub_mul (s^2/p) c, div_mul_cancel₀ _ ht.ne']
  constructor <;> intro h <;> linarith

theorem samePrice (z δ : ℝ) (l : ℕ) (hz : 0 < z) (hd : 0 < δ)
    (lo : (l:ℝ)*δ < z*δ-(z*δ)^3/6) (hi : z ≤ (l:ℝ)+1) :
    (l:ℝ)*δ < Real.sin (z*δ) ∧ Real.sin (z*δ) ≤ ((l:ℝ)+1)*δ ∧
    charge z = l+1 := by
  have low := lo.trans (Real.sin_gt_sub_cube (mul_pos hz hd))
  have up := Real.sin_le (mul_pos hz hd).le
  refine ⟨low, up.trans (mul_le_mul_of_nonneg_right hi hd.le), ?_⟩
  rw [price z hz.le]
  have ht : l < ⌈z⌉₊ := Nat.lt_ceil.mpr (lt_of_mul_lt_mul_right (low.trans_le up) hd.le)
  have hb : ⌈z⌉₊ ≤ l+1 := Nat.ceil_le.mpr (by push_cast; exact hi)
  omega

theorem cap (z a b c : ℝ) (n : ℕ) (hc : 0 < c)
    (h : 0 ≤ gross (Real.sin z) a b - n*c) : (n:ℝ) ≤ 1/c := by
  apply (le_div_iff₀ hc).mpr
  have hs := Real.sin_le_one z
  have ht := Real.neg_one_le_sin z
  nlinarith [loss (Real.sin z) a b, sq_nonneg (Real.sin z-(a-b)/2), sq_nonneg ((a+b)/2)]

theorem hideBeyond (K : ℕ) (hK : 0 < K) :
    ∃ y : ℝ, y ≠ 1 ∧ ∀ k : ℕ, k ≤ K → ActionExchange.OrderedAt 1 y k := by
  have hp : (0:ℝ) < K := by exact_mod_cast hK
  refine ⟨1+1/(K:ℝ), by linarith [show (0:ℝ) < 1/K by positivity], ?_⟩
  intro k hk m
  have ht : (k:ℝ)/K ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hk)
  have hh : (k:ℝ)*(1+1/(K:ℝ)) = k + (k:ℝ)/K := by ring
  constructor
  · intro hl
    rw [mul_one] at hl
    have hlt : k < m := by exact_mod_cast hl
    have hb : (k:ℝ)+1 ≤ m := by exact_mod_cast hlt
    linarith
  · intro hl
    linarith [show 0 ≤ (k:ℝ)/K by positivity]

theorem passiveMatch (s : ℝ) : power s s = s^2 := by unfold power; ring

theorem localSum (δ t : ℝ) (h : 0 < δ) (n : ℕ) (hn : 0 < n)
    (ht : 0 ≤ t) (hu : t ≤ n*δ) :
    ∃ a : ℝ, |a| ≤ 1 ∧ (∑ _ : Fin n, a*δ) = t ∧ (∑ _ : Fin n, a*(-δ)) = -t := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨t/(n*δ), ?_, ?_, ?_⟩
  · rw [abs_div, abs_of_nonneg ht, abs_of_pos (by positivity : 0 < (n:ℝ)*δ),
      div_le_one (by positivity)]
    exact hu
  all_goals simp [nsmul_eq_mul]; field_simp

theorem twoSites :
    Real.sin (2*(Real.pi/12)) = 1/2 ∧
    (58:ℝ)/100 < (2/25-(1/2-Real.pi/12)^2)/(1/25) ∧
    (2/25-(1/2-Real.pi/12)^2)/(1/25) < 59/100 := by
  rw [show 2*(Real.pi/12) = Real.pi/6 by ring, Real.sin_pi_div_six]
  have hp := Real.pi_gt_d4
  have hu := Real.pi_lt_d4
  refine ⟨rfl, ?_, ?_⟩ <;> nlinarith [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hu)]
end ActionLoad
