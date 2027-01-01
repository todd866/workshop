import Mathlib

/-! Timelike renewal in a linear reversible relay. The spacetime
commutator, Gaussian representation and probe model are analytic inputs. -/
namespace ClockRenewal
noncomputable section
open Real Filter Topology Finset

/-- The field shift d, current pointer q and input momentum p can be
recovered when the outgoing variables are kept. -/
def step (g x d q p : ℝ) : ℝ × ℝ × ℝ :=
  let y := q+x+d
  (d-p+g*y,y,p)

def undo (g x : ℝ) (t : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let d := t.1+t.2.2-g*t.2.1
  (d,t.2.1-x-d,t.2.2)

theorem left_inverse (g x d q p : ℝ) : undo g x (step g x d q p) = (d,q,p) := by
  simp only [step,undo,Prod.mk.injEq]
  constructor
  · ring
  · exact ⟨by ring,trivial⟩

theorem right_inverse (g x : ℝ) (t : ℝ × ℝ × ℝ) :
    let u := undo g x t
    step g x u.1 u.2.1 u.2.2 = t := by
  rcases t with ⟨d,y,p⟩
  simp only [step,undo,Prod.mk.injEq]
  exact ⟨by ring,by ring,trivial⟩

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The receiving pointer commutes with the later shifted field.
The minus sign from its conjugate momentum is essential. -/
theorem cancels (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x f q p : E) (g : ℝ)
    (tail : ω x f = 1) (ptr : ω q p = 1) (a : ω x p = 0) (b : ω q f = 0)
    (diag : ω (x+q) (x+q) = 0) : ω (x+q) (f-p+g • (x+q)) = 0 := by
  rw [map_add,map_sub,map_smul,diag,smul_zero,add_zero]
  simp [tail,ptr,a,b]

/-- A future pair keeps the same commutator since the injected
charge has equal bracket against both. -/
theorem preserves (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x y s : E)
    (h : ω x y = 1) (a : ω s x = ω s y) (b : ω x s = -ω s x)
    (e : ω s s = 0) : ω (x+s) (y+s) = 1 := by
  simp only [map_add,LinearMap.add_apply]
  linarith

end

/-- r = 1+g. The input x includes the pointer position, p is the unused
input momentum. These are scalar transfer identities. -/
def shift (s : ℝ) (r x p : ℕ → ℝ) : ℕ → ℝ
  | 0 => s
  | j+1 => r j * shift s r x p j + (r j - 1)*x j - p j

def out (s : ℝ) (r x p : ℕ → ℝ) (j : ℕ) := x j + shift s r x p j

theorem recurrence (s : ℝ) (r x p : ℕ → ℝ) (j : ℕ) :
    out s r x p (j+1) = r j * out s r x p j + x (j+1) - x j - p j := by
  simp only [out,shift]
  ring

def gain (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => r j * gain r j

theorem response (s t : ℝ) (r x p : ℕ → ℝ) (j : ℕ) :
    out s r x p j - out t r x p j = gain r j * (s-t) := by
  induction j with
  | zero => simp [gain,out,shift]
  | succ j ih =>
    rw [gain,recurrence,recurrence t]
    linarith only [congrArg (fun z => r j * z) ih]

theorem exact_sum (s : ℝ) (r x p : ℕ → ℝ) (b : ℕ → ℝ)
    (nonzero : ∀ j, b j ≠ 0) (start : b 0 = 1) (update : ∀ j, b (j+1) = r j * b j)
    (n : ℕ) :
    out s r x p n / b n = s + x n / b n +
      ∑ j ∈ range n, ((1/b j-1/b (j+1))*x j - p j/b (j+1)) := by
  induction n with
  | zero => simp [out,shift,start,add_comm]
  | succ n ih =>
    rw [sum_range_succ,recurrence]
    have a : r n = b (n+1)/b n := (eq_div_iff (nonzero n)).mpr (update n).symm
    rw [a]
    have h := nonzero n
    have h' := nonzero (n+1)
    field_simp at ih ⊢
    rw [ih]
    ring

/-- A normalized limit with nonzero sign gives an eventually alternating
raw sign record without reading back earlier outputs. -/
theorem alternating (y b : ℕ → ℝ) (flip : ∀ j, b j * b (j+1) < 0)
    {l : ℝ} (hl : l ≠ 0) (conv : Tendsto (fun j => y j / b j) atTop (𝓝 l)) :
    ∀ᶠ j in atTop, y j * y (j+1) < 0 := by
  have c := conv.mul (conv.comp (tendsto_add_atTop_nat 1))
  filter_upwards [c.eventually (lt_mem_nhds (mul_self_pos.mpr hl))] with j hj
  change 0 < y j / b j * (y (j+1) / b (j+1)) at hj
  rw [div_mul_div_comm] at hj
  exact (div_pos_iff.mp hj).resolve_left (fun h => (flip j).not_ge h.2.le) |>.1

/-- The inverse-square test covers arbitrary sign and gain schedules. -/
def load (b : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, b i ^ 2
def invLoad (b : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, (1/b i)^2

theorem window_cost (b : ℕ → ℝ) (h : ∀ j, b j ≠ 0) (m n : ℕ) (hmn : m ≤ n) :
    ((n:ℝ)-m)^2 ≤ load b n * (invLoad b n - invLoad b m) := by
  have e := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.Ico m n)
    (r := fun _ => (1:ℝ)) (f := fun i => b i ^ 2) (g := fun i => (1/b i)^2)
    (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
    (fun i _ => by rw [← mul_pow,mul_one_div_cancel (h i)])
  simp only [sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one,Nat.cast_sub hmn] at e
  unfold load invLoad
  rw [← Finset.sum_Ico_eq_sub _ hmn]
  exact e.trans (mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (fun _ hi => mem_range.mpr (mem_Ico.mp hi).2)
      (fun _ _ _ => sq_nonneg _)) (sum_nonneg (fun _ _ => sq_nonneg _)))

theorem horizon_cost (b : ℕ → ℝ) (h : ∀ j, b j ≠ 0) (n : ℕ) {V : ℝ}
    (budget : invLoad b n ≤ 2*V) : (n:ℝ)^2 ≤ 2*V*load b n := by
  have w := window_cost b h 0 n (Nat.zero_le _)
  have z : invLoad b 0 = 0 := by simp [invLoad]
  rw [z,Nat.cast_zero,sub_zero,sub_zero] at w
  have l : 0 ≤ load b n := sum_nonneg (fun _ _ => sq_nonneg _)
  exact w.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right budget l)

/-- One schedule that works forever has strictly superquadratic total
squared amplification. The lower bound on one finite horizon is weaker. -/
theorem forever_cost (b : ℕ → ℝ) (h : ∀ j, b j ≠ 0)
    (hs : Summable (fun j => (1/b j)^2)) :
    Tendsto (fun n : ℕ => load b n / (n:ℝ)^2) atTop atTop := by
  let S := ∑' j, (1/b j)^2
  have cv : Tendsto (invLoad b) atTop (𝓝 S) := hs.hasSum.tendsto_sum_nat
  refine tendsto_atTop.2 (fun K => ?_)
  let R := max K 1
  have hp : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨m,hm⟩ := (cv.eventually (lt_mem_nhds
    (show S-1/(4*R) < S by exact sub_lt_self _ (by positivity)))).exists
  filter_upwards [eventually_ge_atTop (2*m+1)] with n hn
  have last : invLoad b n ≤ S := hs.sum_le_tsum _ (fun _ _ => sq_nonneg _)
  have small : invLoad b n - invLoad b m ≤ 1/(4*R) := by
    change S-1/(4*R) < invLoad b m at hm
    linarith
  have h2 : (2:ℝ)*m ≤ n := by exact_mod_cast (by omega : 2*m ≤ n)
  have h3 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have l : 0 ≤ load b n := sum_nonneg (fun _ _ => sq_nonneg _)
  have sq : ((n:ℝ)/2)^2 ≤ ((n:ℝ)-m)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have bound := sq.trans ((window_cost b h m n (by omega)).trans
    (mul_le_mul_of_nonneg_left small l))
  refine le_trans (le_max_left K (1:ℝ)) ?_
  change R ≤ load b n / (n:ℝ)^2
  field_simp at bound ⊢
  linarith only [bound]

def noise (b : ℕ → ℝ) (n : ℕ) :=
  1/2 + (1/b n)^2 + ∑ j ∈ range n, ((1/b j - 1/b (j+1))^2 + (1/b (j+1))^2)

/-- Independent canonical modes used in the finite realization below. -/
theorem sandwich (b : ℕ → ℝ) (start : b 0 = 1) (n : ℕ) :
    invLoad b (n+1) - 1/2 ≤ noise b n ∧ noise b n ≤ 1/2 + 6*invLoad b (n+1) := by
  have j := sum_le_sum (s := range n) (fun i _ =>
    (show (1/b (i+1))^2 ≤ (1/b i-1/b (i+1))^2+(1/b (i+1))^2 by
      exact le_add_of_nonneg_left (sq_nonneg _)))
  have u := sum_le_sum (s := range n) (fun i _ =>
    (show (1/b i-1/b (i+1))^2+(1/b (i+1))^2 ≤ 2*(1/b i)^2+3*(1/b (i+1))^2 by
      linarith only [sq_nonneg (1/b i+1/b (i+1))]))
  conv_rhs at u => rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have e := sum_range_succ' (fun i => (1/b i)^2) n
  rw [start,div_one,one_pow] at e
  unfold invLoad noise
  have f := sum_range_succ (fun i => (1/b i)^2) n
  have v : 0 ≤ ∑ i ∈ range n, (1/b i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  constructor <;> linarith only [j,u,e,f,v,sq_nonneg (1/b n)]

theorem lasting_iff (b : ℕ → ℝ) (start : b 0 = 1) :
    (∃ V : ℝ, ∀ n, noise b n ≤ V) ↔ Summable (fun j => (1/b j)^2) := by
  constructor
  · rintro ⟨V,hV⟩
    apply summable_of_sum_range_le (c := V+1/2) (fun _ => sq_nonneg _)
    intro n
    change invLoad b n ≤ V + 1/2
    have e : invLoad b n ≤ invLoad b (n+1) := by
      unfold invLoad
      rw [sum_range_succ]
      exact le_add_of_nonneg_right (sq_nonneg _)
    linarith only [e,(sandwich b start n).1,hV n]
  · intro h
    refine ⟨1/2+6*∑' j, (1/b j)^2,fun n => (sandwich b start n).2.trans ?_⟩
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (h.sum_le_tsum (range (n+1)) (fun _ _ => sq_nonneg _)) (by norm_num)) _

theorem doubled (n : ℕ) :
    noise (fun i => (-2:ℝ)^i) n = 23/6 - 7/3*(1/4:ℝ)^n := by
  induction n with
  | zero => norm_num [noise]
  | succ n ih =>
    unfold noise at ih ⊢
    rw [sum_range_succ]
    have e : (1/((-2:ℝ)^n))^2 = (1/4:ℝ)^n := by
      rw [div_pow,one_pow, ← pow_mul, Nat.mul_comm, pow_mul,one_div,one_div,inv_pow]
      norm_num
    dsimp only at ih ⊢
    rw [pow_succ (-2:ℝ) n,pow_succ (1/4:ℝ) n]
    rw [show (1:ℝ)/((-2)^n * -2) = (1/(-2:ℝ)^n)*(-1/2) by ring]
    linarith only [ih,e]

theorem limiting_noise :
    Tendsto (noise (fun i => (-2:ℝ)^i)) atTop (𝓝 (23/6)) := by
  simp_rw [funext doubled]
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).const_mul (7/3)).const_sub (23/6)

/-- Deterministic sufficient condition on a joint sample of the actual
output records. No joint classical assignment to the input field is needed. -/
theorem convergence (y b : ℕ → ℝ) (nz : ∀ i, b i ≠ 0) (start : b 0 = 1)
    (hs : Summable (fun i => (y (i+1) - (b (i+1)/b i)*y i) / b (i+1))) :
    ∃ l : ℝ, Tendsto (fun i => y i / b i) atTop (𝓝 l) := by
  let f i := (y (i+1) - (b (i+1)/b i)*y i) / b (i+1)
  have ident (i : ℕ) : f i = y (i+1)/b (i+1) - y i/b i := by
    unfold f
    field_simp [nz i,nz (i+1)]
  have eq (n : ℕ) : y n / b n = (∑ i ∈ range n, f i) + y 0 := by
    simp_rw [ident]
    rw [sum_range_sub (fun i => y i / b i), start,div_one,sub_add_cancel]
  refine ⟨(∑' i, f i)+y 0, ?_⟩
  simp_rw [eq]
  exact hs.hasSum.tendsto_sum_nat.add_const (y 0)

/-- The inverse-square constraint also follows just from the input pointer
momenta, independent of the covariance of the field. -/
theorem pointer_floor (b : ℕ → ℝ) (start : b 0 = 1) (n : ℕ) (v : ℝ)
    (hp : (∑ j ∈ range n, (1/b (j+1))^2)/2 ≤ v) :
    invLoad b (n+1) ≤ 1+2*v := by
  unfold invLoad
  rw [sum_range_succ',start,div_one,one_pow]
  linarith

theorem powered (n : ℕ) :
    (1:ℝ)/2 * ((-2:ℝ)^n)^2 * noise (fun i => (-2:ℝ)^i) n =
    (23/12:ℝ)*4^n - 7/6 := by
  rw [doubled,← pow_mul,Nat.mul_comm,pow_mul,show (-2:ℝ)^2 = 4 by norm_num]
  have e : (4:ℝ)^n * (1/4:ℝ)^n = 1 := by rw [← mul_pow]; norm_num
  linarith only [e]

end
end ClockRenewal

#print axioms ClockRenewal.left_inverse
#print axioms ClockRenewal.right_inverse
#print axioms ClockRenewal.cancels
#print axioms ClockRenewal.preserves
#print axioms ClockRenewal.recurrence
#print axioms ClockRenewal.response
#print axioms ClockRenewal.exact_sum
#print axioms ClockRenewal.alternating
#print axioms ClockRenewal.window_cost
#print axioms ClockRenewal.horizon_cost
#print axioms ClockRenewal.forever_cost
#print axioms ClockRenewal.sandwich
#print axioms ClockRenewal.lasting_iff
#print axioms ClockRenewal.doubled
#print axioms ClockRenewal.limiting_noise
#print axioms ClockRenewal.convergence
#print axioms ClockRenewal.pointer_floor
#print axioms ClockRenewal.powered
