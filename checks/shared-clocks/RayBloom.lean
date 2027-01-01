import Mathlib

/- Autonomous private rotations with a constant incident field.
The model, convergence argument and growth law are in CLOCK_RAY_BLOOM.md. -/
namespace RayBloom
noncomputable section

/-- Scalar line port. A is the incoming wave and s-A the outgoing wave. -/
theorem port (A s g : ℝ) :
    g*A^2 - g*(s-A)^2 = g*(2*A-s)*s := by ring

def rad (x y : ℝ) := x^2 + y^2

/-- A quadrature pair with gain c and additional line efforts p,q. -/
theorem radial_work (x y w c p q : ℝ) :
    x*(-w*y+c*x+p) + y*(w*x+c*y+q) = c*rad x y + x*p + y*q := by
  unfold rad
  ring

theorem rotary (x y w c : ℝ) :
    x*(w*x+c*y) - y*(-w*y+c*x) = w*rad x y := by
  unfold rad
  ring

/-- Interchange the two quadrature pairs, reflecting the second coordinate.
The gain sign changes, and the reflected line efforts are negated. -/
theorem reverse_pair (x y w c p q : ℝ) :
    -w*(-y)+(-c)*x+(-p) = -(-w*y+c*x+p) ∧
    w*x+(-c)*(-y)+q = w*x+c*y+q := by
  constructor <;> ring

theorem reverse_port (s a g : ℝ) :
    g*(2*(-(s-a))-(-s)) = g*(2*a-s) ∧ -s-(-(s-a)) = -a := by
  constructor <;> ring

theorem reverse_quadrature_port (s a g : ℝ) :
    g*(2*(s-a)-s) = -(g*(2*a-s)) ∧ s-(s-a) = a := by
  constructor <;> ring

def speedIn (v x y : ℝ) := v+x-y
def effort (v x y : ℝ) := 2-speedIn v x y

theorem reversed_speed (v x y : ℝ) : speedIn (-v) y x = -speedIn v x y := by
  unfold speedIn
  ring

theorem power (v x y g t : ℝ) :
    let f := effort v x y
    v*(f-g*v+t) + (f-1)*x + (-f-1)*y + (g*v^2+x+y)
      + (speedIn v x y-1)^2 = 1 + v*t := by
  unfold effort speedIn
  ring

/-- Half the derivative of x-X-X log(x/X) when x' = 2(f-1)x. -/
theorem storage_rate (x X f : ℝ) (hx : 0 < x) :
    (1-X/x)*(2*(f-1)*x)/2 = (x-X)*(f-1) := by
  field_simp

theorem lyapunov (v V x X y g : ℝ) (h : X*(1-effort V X 0) = 0) :
    let f := effort v x y
    let F := effort V X 0
    (v-V)*(f-F-g*(v-V)) + (x-X)*(f-1) + y*(-f-1)
    = -g*(v-V)^2-(f-F)^2-(1-F)*x-(1+F)*y := by
  dsimp [effort, speedIn] at *
  linarith

theorem decay (v V x y f F g : ℝ) (hg : 0 < g)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : 0 < F) (hu : F ≤ 1) :
    -g*(v-V)^2-(f-F)^2-(1-F)*x-(1+F)*y ≤ 0 := by
  have h := mul_nonneg (sub_nonneg.mpr hu) hx
  have h' : 0 ≤ (1+F)*y := by positivity
  nlinarith [mul_nonneg hg.le (sq_nonneg (v-V)), sq_nonneg (f-F)]

theorem active (G m c : ℝ) (hm : 0 < m) (hg : m < G) (hc : 0 ≤ c) :
    let V := (m+c)/(G+c)
    0 < 1 - V ∧ effort V (1-V) 0 = 1 ∧
    (m-c) + c*(2-V) = G*V ∧
    m-(G*V^2 + (m-c)*(1-V)) = c*((G-m)/(G+c))^2 := by
  have hp : 0 < G+c := by linarith
  dsimp [effort, speedIn]
  refine ⟨sub_pos.mpr ((div_lt_one hp).mpr (by linarith)), ?_, ?_, ?_⟩
  · ring
  · field_simp
    ring
  · field_simp
    ring

theorem quiet (G m : ℝ) (hm : 0 < m) (hg : 0 < G) (hu : G ≤ m) :
    let V := 2*m/(G+m)
    0 < effort V 0 0 ∧ effort V 0 0 ≤ 1 ∧ m*effort V 0 0 = G*V ∧
    m-G*V^2 = m*((m-G)/(m+G))^2 := by
  have hp : 0 < G+m := by positivity
  dsimp [effort, speedIn]
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
    linarith
  · field_simp
    linarith
  · field_simp
    ring
  · rw [add_comm m G]
    field_simp
    ring

theorem unlock (G m c : ℝ) (hm : 0 < m) (hg : m < G) (hc : 0 < c) :
    0 < c*((G-m)/(G+c))^2 := by
  have h : 0 < G-m := by linarith
  have h' : 0 < G+c := by linarith
  positivity

/-- A fixed two-load family with a shrinking positive excess. -/
theorem counts_step (p q : ℤ) (h : p^2-p*q-q^2 = -1) :
    (2*p+q)^2 - (2*p+q)*(p+q) - (p+q)^2 = -1 := by
  linarith

theorem conjugate (a b φ : ℝ) (h : φ^2 = φ+1) :
    (φ*b-a)*(a+(φ-1)*b) = b^2+a*b-a^2 := by
  linarith [congrArg (fun t => t*b^2) h]

theorem small_excess (p q φ : ℝ) (hp : q ≤ p) (hq : 0 < q)
    (hφ : 1 < φ) (he : (φ*q-p)*(p+(φ-1)*q)=1) :
    0 < φ*q-p ∧ q*(φ*q-p) < 1 := by
  have h : q < p+(φ-1)*q := by nlinarith
  have h' : 0 < φ*q-p := pos_of_mul_pos_left (by linarith : 0 < (φ*q-p)*(p+(φ-1)*q))
    (by linarith)
  exact ⟨h', by nlinarith [mul_lt_mul_of_pos_left h h']⟩

theorem no_subblock (p q a b : ℤ) (φ : ℝ)
    (hp : 0 ≤ b) (hb : b ≤ q) (hq : 0 < q)
    (hd : (q:ℝ)*(φ*q-p) < 1)
    (hl : 0 < φ*b-a) (hu : φ*b-a < φ*q-p)
    (hne : b*p ≠ a*q) : False := by
  have h₁ : (0:ℝ) ≤ b := by exact_mod_cast hp
  have h₂ : (b:ℝ) ≤ q := by exact_mod_cast hb
  have h₃ : (0:ℝ) < q := by exact_mod_cast hq
  have ht : 0 < φ*q-p := hl.trans hu
  have h₄ : |(b:ℝ)*p-a*q| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith [mul_nonneg h₁ ht.le, mul_le_mul_of_nonneg_right h₂ ht.le]
  have h₅ : |b*p-a*q| < 1 := by exact_mod_cast h₄
  rw [abs_lt] at h₅
  omega

def reflection (x : ℝ) := ((1-x)/(1+x))^2

theorem curved (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (ux : x ≤ 1) (uy : y ≤ 1) :
    (x-y)^2/4 ≤ reflection x - reflection y + 4*(1-y)/(1+y)^3*(x-y) := by
  have a : 0 < 1+x := by positivity
  have b : 0 < 1+y := by positivity
  have hp : (1+x)^2*(1+y)^2 ≤ 16 := by
    have h : (1+x)*(1+y) ≤ 4 := by nlinarith
    rw [← mul_pow]
    nlinarith [mul_pos a b]
  have h : (1:ℝ)/4 ≤ 4*(2*(1+x)+(1+y)-(1+x)*(1+y))/((1+x)^2*(1+y)^3) := by
    calc
      _ ≤ 4/((1+x)^2*(1+y)^2) := by field_simp; linarith
      _ ≤ _ := by
        field_simp
        nlinarith [mul_nonneg a.le (sub_nonneg.mpr uy)]
  calc
    _ = (x-y)^2*(1/4) := by ring
    _ ≤ (x-y)^2*(4*(2*(1+x)+(1+y)-(1+x)*(1+y))/((1+x)^2*(1+y)^3)) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by
      unfold reflection
      field_simp
      ring

theorem poor_join (m k x y z : ℝ) (hm : 0 < m) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ux : x ≤ 1) (uy : y ≤ 1) (uz : z ≤ 1)
    (h : m*x+k*y = (m+k)*z) :
    m*k*(x-y)^2/(4*(m+k)) ≤
    m*reflection x+k*reflection y-(m+k)*reflection z := by
  have a := mul_le_mul_of_nonneg_left (curved x z hx hz ux uz) hm.le
  have b := mul_le_mul_of_nonneg_left (curved y z hy hz uy uz) hk.le
  have h₁ := congrArg (fun u => (4*(1-z)/(1+z)^3)*u) h
  have h₂ : m*k*(x-y)^2/(4*(m+k)) = m*((x-z)^2/4)+k*((y-z)^2/4) := by
    have hp : 0 < m+k := by positivity
    field_simp
    nlinarith [congrArg (fun w : ℝ => w^2) (show m*x+k*y-(m+k)*z = 0 by linarith)]
  rw [h₂]
  linarith

theorem deficit_loss (m D : ℝ) (hm : 0 < m) (hd : 0 < D) (hu : D < m) :
    D^2/(4*m) ≤ m*reflection (1-D/m) := by
  have h : 0 < 1+(1-D/m) := by
    have : D/m < 1 := (div_lt_one hm).mpr hu
    linarith
  have a : D/(2*m) ≤ (1-(1-D/m))/(1+(1-D/m)) := by
    rw [show 1-(1-D/m) = D/m by ring, show D/(2*m) = D/m/2 by ring]
    exact div_le_div_of_nonneg_left (by positivity) h
      (by linarith [show 0 < D/m by positivity])
  unfold reflection
  rw [show D^2/(4*m) = m*(D/(2*m))^2 by field_simp; ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a 2) hm.le

theorem residual (D H m : ℝ) (hm : 0 < m) (hh : 0 < H) (hl : H ≤ D) :
    D*H/(4*m) ≤ D^2/(4*m)-(D-H)^2/(4*m) := by
  field_simp
  nlinarith

theorem mixed_price (D H m k n : ℝ) (hm : 0 < m) (hk : 0 < k)
    (h₁ : 1/(2*m) ≤ D) (h₂ : 1/(2*k) ≤ H) (h₃ : m ≤ n) (h₄ : k ≤ n) :
    1/(16*n^3) ≤ D*H/(4*m) := by
  have hn : 0 < n := by linarith
  have h : m^2*k ≤ n^3 := by
    rw [pow_succ n 2]
    exact mul_le_mul (pow_le_pow_left₀ hm.le h₃ 2) h₄ hk.le (sq_nonneg _)
  calc
    _ ≤ (1/(2*m))*(1/(2*k))/(4*m) := by field_simp; linarith
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity)
      (le_trans (by positivity) h₁)) (by positivity)

theorem geared_reverse (α v : ℝ) : α*(-v) = -(α*v) := by ring

theorem no_finite_erasure (x s : ℝ) (hx : 0 < x) :
    0 < x*Real.exp (2*s) := by positivity

/-- The physical output has the additional normalisation 1/sqrt(n). -/
def sample {n : ℕ} (u a : Fin n → ℂ) (k : ℕ) :=
  ∑ i, a i * u i ^ k

theorem turn_sum {n : ℕ} (u : Fin n → ℂ) (hn : ∀ i, u i ≠ 0)
    (hu : ∀ i, u i ^ n = 1) (hd : Function.Injective u) (i j : Fin n) :
    (∑ k ∈ Finset.range n, (u i / u j)^k) = if i = j then (n : ℂ) else 0 := by
  by_cases h : i = j
  · subst i
    simp [div_self (hn j)]
  · have h₁ : u i / u j ≠ 1 := by
      intro hh
      exact h (hd ((div_eq_one_iff_eq (hn j)).mp hh))
    rw [ite_eq_right h, geom_sum_eq h₁, div_pow, hu, hu]
    simp

theorem decode {n : ℕ} (u a : Fin n → ℂ) (hn : ∀ i, u i ≠ 0)
    (hu : ∀ i, u i ^ n = 1) (hd : Function.Injective u) (j : Fin n) :
    (∑ k ∈ Finset.range n, sample u a k / (u j)^k) = (n : ℂ)*a j := by
  unfold sample
  simp only [Finset.sum_div, mul_div_assoc, ← div_pow]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, turn_sum u hn hu hd]
  simp [mul_ite, mul_comm]

theorem collision (a b u : ℂ) (h : a ≠ b) :
    (a,b) ≠ (b,a) ∧ ∀ k : ℕ, a*u^k+b*u^k = b*u^k+a*u^k := by
  constructor
  · exact fun e => h (congrArg Prod.fst e)
  · intro k
    ring

theorem unique_word {n : ℕ} (u a b : Fin n → ℂ) (hn : ∀ i, u i ≠ 0)
    (hu : ∀ i, u i ^ n = 1) (hd : Function.Injective u)
    (h : ∀ k < n, sample u a k = sample u b k) : a = b := by
  funext j
  have h₁ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fin.pos j))
  apply mul_left_cancel₀ h₁
  rw [← decode u a hn hu hd j, ← decode u b hn hu hd j]
  exact Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.mp hk)]

/-- Eliminate one frequency using successive samples. This also works when
the frequencies do not share a finite period. -/
theorem weights_zero {ι : Type} (u : ι → ℂ) (hd : Function.Injective u)
    (s : Finset ι) (a : ι → ℂ)
    (h : ∀ k < s.card, ∑ i ∈ s, a i * u i ^ k = 0) :
    ∀ j ∈ s, a j = 0 := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | @insert t s ht ih =>
    simp only [Finset.card_insert_of_notMem ht, Finset.sum_insert ht] at h
    have tail : ∀ j ∈ s, a j = 0 := by
      have recTail := ih (fun i => a i*(u i-u t)) (by
        intro k hk
        have h₁ := h k (by omega)
        have h₂ := h (k+1) (by omega)
        calc
          _ = (∑ i ∈ s, a i * u i ^ (k+1)) - u t * (∑ i ∈ s, a i * u i ^ k) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intros
            ring
          _ = 0 := by
            rw [pow_succ] at h₂
            linear_combination h₂ - u t * h₁)
      intro j hj
      apply (mul_eq_zero.mp (recTail j hj)).resolve_right
      exact sub_ne_zero.mpr (fun eq => ht ((hd eq) ▸ hj))
    have h₀ := h 0 (by omega)
    simp only [pow_zero, mul_one, Finset.sum_eq_zero tail, add_zero] at h₀
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · exact h₀
    · exact tail j hjs

theorem distinct_turns {n : ℕ} (u a b : Fin n → ℂ) (hd : Function.Injective u)
    (h : ∀ k < n, sample u a k = sample u b k) : a = b := by
  funext j
  apply sub_eq_zero.mp
  apply weights_zero u hd Finset.univ (fun i => a i - b i) _ j (Finset.mem_univ j)
  intro k hk
  simp only [Finset.card_univ, Fintype.card_fin] at hk
  simp only [sub_mul, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (h k hk)

end
end RayBloom
