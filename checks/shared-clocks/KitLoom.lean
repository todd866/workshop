import KitMosaic

/-! Local half-turn inheritance and the growth test in KIT_LOOM.md. -/
namespace KitLoom

def oddMask (v : ℕ) : Bool :=
  ((v.testBit 0 ^^ v.testBit 1) ^^ v.testBit 2) ^^ v.testBit 3

def masks (b : Bool) := (List.range 16).filter fun v => oddMask v == b

/-- The order of the four representatives within a half turn. -/
def layouts :=
  let r := List.range 4
  r.flatMap fun i => (r.erase i).flatMap fun j =>
    ((r.erase i).erase j).map fun k => [i,j,k] ++ (((r.erase i).erase j).erase k)

def firing (a : List ℕ) (v : ℕ) :=
  a.filter (fun i => !(v.testBit i)) ++ a.filter (fun i => v.testBit i)

/-- Evaluate the contact experiment once per possible firing order. -/
def counts : List ℕ := layouts.map KitMosaic.count

def results : List ℕ :=
  [256,250,260,260,250,250,262,260,262,262,260,260,
   260,260,262,262,260,262,250,250,260,260,250,256]

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem experiments : counts = results := by decide +kernel

/- Every order used below has an entry in the table. -/
set_option maxHeartbeats 2500000 in
theorem covered :
    layouts.all (fun a => (List.range 16).all fun v =>
      layouts.contains (firing a v)) = true := by decide +kernel

def score (w : List ℕ) (a : List ℕ) (b : Bool) :=
  ((masks b).map fun v => w[layouts.idxOf (firing a v)]?.getD 0).sum

def table (w : List ℕ) := layouts.map fun a => (score w a false, score w a true)

def valid (t : List (ℕ × ℕ)) : Prop :=
  t.length = 24 ∧ t.count (2060,2056) = 2 ∧ t.count (2032,2036) = 6 ∧
    t.count (2068,2064) = 10 ∧ t.count (2080,2084) = 6 ∧
    (t.map Prod.fst).sum = 49472 ∧ (t.map Prod.snd).sum = 49472 ∧
    t.all (fun p => p.1 ≤ 2080 && p.2 ≤ 2084 && p.1+p.2 ≤ 4164) = true

set_option maxHeartbeats 4000000 in
theorem all_orders : valid (table counts) := by
  rw [experiments]
  unfold valid
  decide +kernel

/-- Three independent cell coins flip the incident pairs. -/
def kicks := (([0,3] : List ℕ).flatMap fun u =>
  ([0,6] : List ℕ).flatMap fun v => ([0,12] : List ℕ).map fun w => u ^^^ v ^^^ w)

theorem fibres :
    (List.range 16).all (fun z =>
      ((masks (oddMask z)).all fun v => (kicks.map (fun k => z ^^^ k)).count v == 1) &&
      (List.range 4).all (fun j =>
        ((kicks.map (fun k => (z ^^^ k) &&& (15 - 2^j))).eraseDups.length == 8))) = true := by
  decide +kernel

section Moments
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable (A : V →ₗ[ℝ] V) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)

def power : ℕ → V →ₗ[ℝ] V
  | 0 => LinearMap.id
  | n+1 => A.comp (power n)

theorem shift (n : ℕ) (x : V) : power A n (A x) = A (power A n x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [power, LinearMap.comp_apply, ih]

theorem positive_power (symm : ∀ x y, B (A x) y = B x (A y))
    (diag : ∀ x, 0 ≤ B x x) (psd : ∀ x, 0 ≤ B x (A x))
    (n : ℕ) (x : V) : 0 ≤ B x (power A n x) := by
  match n with
  | 0 => exact diag x
  | 1 => exact psd x
  | k+2 =>
    change 0 ≤ B x (A (A (power A k x)))
    rw [← symm, ← shift]
    exact positive_power symm diag psd k (A x)

/-- Positivity of a symmetric transfer operator on the inner product
space implies the local moment inequality. -/
theorem moments (symm : ∀ x y, B (A x) y = B x (A y))
    (diag : ∀ x, 0 ≤ B x x) (psd : ∀ x, 0 ≤ B x (A x))
    (x : V) (n : ℕ) (a b : ℝ) :
    0 ≤ a^2 * B x (power A n x) + 2*a*b * B x (power A (n+1) x) +
      b^2 * B x (power A (n+2) x) := by
  have h := positive_power A B symm diag psd n (a • x + b • A x)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, shift, symm] at h
  change 0 ≤ a^2 * B x (power A n x) + 2*a*b * B x (A (power A n x)) +
    b^2 * B x (A (A (power A n x)))
  linarith only [h]

end Moments

/-- For a positive sequence, nonnegative quadratic forms at consecutive
triples imply that successive expected outputs cannot decrease. -/
theorem step {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (pos : ∀ a b : ℝ, 0 ≤ a^2*x + 2*a*b*y + b^2*z) :
    y/x ≤ z/y := by
  apply (div_le_div_iff₀ hx hy).mpr
  apply le_of_mul_le_mul_left _ hx
  linarith only [pos y (-x)]

theorem history (T : ℕ → ℝ) (start : T 0 = 1) (pos : ∀ i, 0 < T i)
    (mono : Monotone fun i => T (i+1)/T i) (n : ℕ) :
    T n ≤ (T (n+1)/T n)^n := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    rw [pow_succ]
    calc
      T (n+1) = T n * (T (n+1)/T n) := by field_simp [(pos n).ne']
      _ ≤ (T (n+1)/T n)^n * (T (n+1)/T n) :=
        mul_le_mul_of_nonneg_right ih (div_nonneg (pos _).le (pos _).le)
      _ ≤ _ := by
        have h : T (n+1)/T n ≤ T (n+1+1)/T (n+1) := mono (Nat.le_succ n)
        exact mul_le_mul (pow_le_pow_left₀ (div_nonneg (pos _).le (pos _).le) h _)
          h (div_nonneg (pos _).le (pos _).le) (pow_nonneg (div_nonneg (pos _).le (pos _).le) _)

/-- Finite-depth bound with no evaluation of millionth powers. -/
theorem dilution {k : ℕ} (hk : 1 ≤ (k:ℝ)*(5/1000000)) {u : ℝ} (hu : 0 ≤ u) (he : u ≤ 1 - 5/1000000) :
    u^k ≤ 1/2 := by
  have h : 2 ≤ (1+(5:ℝ)/1000000)^k := by
    apply le_trans _ (one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 5/1000000) k)
    linarith
  have h' : (1+5/1000000)*u ≤ 1 := by linarith only [he]
  have m := pow_le_pow_left₀ (by positivity : 0 ≤ (1+5/1000000)*u) h' k
  rw [mul_pow, one_pow] at m
  linarith only [m, mul_le_mul_of_nonneg_right h (pow_nonneg hu k)]

theorem million {u : ℝ} (hu : 0 ≤ u) (he : u ≤ 1 - 5/1000000)
    {n : ℕ} (hn : 1000000 ≤ n) : u^n < 81/2048 := by
  calc
    u^n ≤ u^(200000*5) := pow_le_pow_of_le_one hu (by linarith) hn
    _ = (u^200000)^5 := pow_mul _ _ _
    _ ≤ (1/2:ℝ)^5 := pow_le_pow_left₀ (pow_nonneg hu _) (dilution (by norm_num) hu he) _
    _ < _ := by norm_num
/-- A positive-mass founder class surviving at factor r gives a bound
on current growth, assuming a nondecreasing ratio and the mass floor. -/
theorem from_founders (T : ℕ → ℝ) (start : T 0 = 1) (pos : ∀ i, 0 < T i)
    (mono : Monotone fun i => T (i+1)/T i)
    {n : ℕ} (late : 1000000 ≤ n) {r : ℝ} (hr : 0 < r)
    (keep : 81/2048 * r^n ≤ T n) :
    (1-5/1000000)*r < T (n+1)/T n := by
  by_contra! rev
  have h := million (div_nonneg (div_nonneg (pos (n+1)).le (pos n).le) hr.le)
    ((div_le_iff₀ hr).mpr rev) late
  rw [div_pow] at h
  exact (not_lt_of_ge (keep.trans (history T start pos mono n))) ((div_lt_iff₀
    (pow_pos hr n)).mp h)

noncomputable def base : ℝ := 1/2 - 1415/4096

/-- Full-population mean, odd fraction and one-bit intervention.
The upper bounds use the unperturbed discrete scores plus a drift allowance. -/
theorem readout {p odd blind : ℝ}
    (grow : (1-5/1000000)*((1-4/1000000)*(base+1042/2048)) < base+p)
    (cap : p ≤ ((1-odd)*1040+odd*1042)/2048+1/1000000)
    (erase : blind ≤ 1041/2048+1/1000000) :
    992/1000 < odd ∧ 48/100000 < p-blind ∧ 6*(1415/4096) < 5*(p-3/32) := by
  unfold base at grow
  constructor
  · linarith
  constructor <;> linarith

theorem founder_cost {p : ℝ} (early : p ≤ 24736/(24*2048)+1/1000000) :
    5*(p-3/32) < 6*(1415/4096) := by linarith

theorem seed_volume :
    (1/2:ℝ)*(6/24)*(1-4/16)^4 = 81/2048 := by norm_num

theorem drift_budget : (6:ℝ)*2*5*(1/10^10)*64 < 1/1000000 := by norm_num

theorem survive_reset : (1:ℝ)-4/1000000 ≤ (1-1/1000000)^4 := by norm_num

/-- A mixed route takes one adjustable cell per four rigid cells.
Pool the deficit in adjustable cells uniformly from pure-line offspring. -/
noncomputable def advance (g z : ℝ) := (g*z - 1415/20480)/(19/32)

theorem accounting (x y g : ℝ) (hy : 0 < y) :
    (5*x*g + y*(19/32-1415/4096) - y*(19/32)) / (5*(y*(19/32))) =
      advance g (x/y) := by
  unfold advance
  field_simp
  ring

theorem rescue {g h : ℝ}
    (lo : base + 24736/(24*2048) - 4/10000000 ≤ g)
    (hi : g ≤ base + 24736/(24*2048) + 4/10000000)
    (variance : 81/2048 * ((1-4/1000000)*(2717/4096)-g)^2 ≤ g*(h-g)) :
    107876/100000 < advance g (1078766/1000000) ∧
    advance g (1078766/1000000) < 1078766/1000000 ∧
    6577976/10000000 < h := by
  unfold base at lo hi
  unfold advance
  refine ⟨by linarith, by linarith, ?_⟩
  have gap : 553/100000 ≤ (1-4/1000000)*(2717/4096)-g := by linarith
  have a := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 553/100000) gap 2
  by_contra! e
  have b : g*(h-g) ≤ (658/1000) * (6577976/10000000 -
      (633/4096 + 24736/(24*2048) - 4/10000000)) := by
    calc
      _ ≤ g*(6577976/10000000 - (633/4096 + 24736/(24*2048) - 4/10000000)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
  linarith only [variance, a, b]

theorem spread {g z : ℝ} (hg : 6577976/10000000 ≤ g) (hz : 107876/100000 ≤ z) :
    z + 1/10000000 < advance g z := by
  unfold advance
  nlinarith

theorem reset_loss {g z : ℝ} (hg : g ≤ base + 24736/(24*2048) + 4/10000000)
    (hz : 0 ≤ z) (hi : z ≤ 1078766/1000000) :
    advance g z < z - 1/2000000 := by
  unfold advance base at *
  nlinarith

/-- The analytic input is a moment representation of positive masses,
a surviving class, and the drift-adjusted timing caps. -/
theorem selection {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] V) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x : V)
    (symm : ∀ u v, B (A u) v = B u (A v))
    (diag : ∀ u, 0 ≤ B u u) (psd : ∀ u, 0 ≤ B u (A u))
    (T : ℕ → ℝ) (rep : ∀ i, T i = B x (power A i x))
    (start : T 0 = 1) (pos : ∀ i, 0 < T i)
    {n : ℕ} (late : 1000000 ≤ n)
    (keep : 81/2048 * ((1-4/1000000)*(base+1042/2048))^n ≤ T n)
    {p odd blind : ℝ} (mean : T (n+1)/T n = base+p)
    (cap : p ≤ ((1-odd)*1040+odd*1042)/2048+1/1000000)
    (erase : blind ≤ 1041/2048+1/1000000) :
    992/1000 < odd ∧ 48/100000 < p-blind ∧ 6*(1415/4096) < 5*(p-3/32) := by
  have mono : Monotone fun i => T (i+1)/T i := by
    apply monotone_nat_of_le_succ
    intro i
    apply step (pos i) (pos (i+1))
    intro a b
    rw [rep i, rep (i+1), rep (i+1+1)]
    exact moments A B symm diag psd x i a b
  apply readout _ cap erase
  rw [← mean]
  exact from_founders T start pos mono late (by unfold base; norm_num) keep

end KitLoom
