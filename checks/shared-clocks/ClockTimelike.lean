import Mathlib

/-! Strictly ordered detector windows. Variance is a quadratic form and
the real commutator form between successive windows has one common
component plus the Gram form of every remaining channel. Their realization by the field is an analytic input. -/
namespace ClockTimelike
noncomputable section
open Real Filter Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

structure Noise (E : Type*) [AddCommGroup E] [Module ℝ E] where
  pair : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  comm : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  extra : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  sym : ∀ x y, extra x y = extra y x
  cost : ∀ x, 0 ≤ extra x x
  covSym : ∀ x y, pair x y = pair y x
  skew : ∀ x y, comm x y = -comm y x
  nonneg : ∀ x, 0 ≤ pair x x
  uncertainty : ∀ x y, comm x y ≤ pair x x + pair y y

variable (N : Noise E)

def Noise.var (Q : Noise E) (x : E) := Q.pair x x
def Noise.budget (Q : Noise E) (x : E) := Q.var x + Q.extra x x / 2

theorem budget_nonneg (a : E) : 0 ≤ N.budget a :=
  add_nonneg (N.nonneg _) (div_nonneg (N.cost _) (by norm_num))

def avg (a b c d : E) : E := (4:ℝ)⁻¹ • (a+b+c+d)
def first (a b c d : E) : E := (2:ℝ)⁻¹ • (a+b-c-d)
def second (a b c d : E) : E := (2:ℝ)⁻¹ • (b+c-a-d)
def last (a b c d : E) : E := (2:ℝ)⁻¹ • (a-b+c-d)

theorem split (a b c d : E) :
    N.var a + N.var b + N.var c + N.var d =
    4*N.var (avg a b c d) + N.var (first a b c d) +
    N.var (second a b c d) + N.var (last a b c d) := by
  simp only [Noise.var, avg, first, second, last, map_add, map_sub, map_smul,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem diag (a : E) : N.comm a a = 0 := by linarith [N.skew a a]

/-- Auxiliary fields enter through a Gram form. Only three squares are needed
to control the signed cross term, independent of the number of fields. -/
theorem gram (a b c d : E) :
    4 * N.extra (avg a b c d) (avg a b c d) ≤
      N.extra a a + N.extra b b + N.extra c c + N.extra d d +
      N.extra a b + N.extra b c + N.extra c d - N.extra a d := by
  have ident : 4 * (N.extra a a + N.extra b b + N.extra c c + N.extra d d +
      N.extra a b + N.extra b c + N.extra c d - N.extra a d -
      4 * N.extra (avg a b c d) (avg a b c d)) =
      2 * N.extra (a-d) (a-d) + N.extra (a-d+b-c) (a-d+b-c) + 2 * N.extra (b+c) (b+c) := by
    simp only [avg, map_add, map_sub, map_smul, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [N.sym b a, N.sym c a, N.sym d a, N.sym c b, N.sym d b, N.sym d c]
    ring
  linarith only [ident,N.cost (a-d),N.cost (a-d+b-c),N.cost (b+c)]

theorem contrast (a b c d : E)
    (ab : N.comm a b = 1 + N.extra a b) (ac : N.comm a c = 1 + N.extra a c) (ad : N.comm a d = 1 + N.extra a d)
    (bc : N.comm b c = 1 + N.extra b c) (bd : N.comm b d = 1 + N.extra b d) (cd : N.comm c d = 1 + N.extra c d) :
    N.comm (first a b c d) (second a b c d) =
      1 + (N.extra a b + N.extra b c + N.extra c d - N.extra a d)/2 := by
  simp only [first, second, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, diag, ab, ac, ad, bc, bd, cd]
  rw [N.skew b a, N.skew c a, N.skew d a, N.skew c b, N.skew d b, N.skew d c]
  rw [ab, ac, ad, bc, bd, cd]
  ring

theorem four (a b c d : E)
    (ab : N.comm a b = 1 + N.extra a b) (ac : N.comm a c = 1 + N.extra a c) (ad : N.comm a d = 1 + N.extra a d)
    (bc : N.comm b c = 1 + N.extra b c) (bd : N.comm b d = 1 + N.extra b d) (cd : N.comm c d = 1 + N.extra c d) :
    4*N.budget (avg a b c d) + 1 ≤ N.budget a + N.budget b + N.budget c + N.budget d := by
  have h := N.uncertainty (first a b c d) (second a b c d)
  rw [contrast N a b c d ab ac ad bc bd cd] at h
  have e := split N a b c d
  unfold Noise.budget
  unfold Noise.var at e ⊢
  linarith only [e, h, N.nonneg (last a b c d), gram N a b c d]

def block (X : ℕ → E) : ℕ → ℕ → E
  | 0, p => X p
  | k+1, p => avg (block X k p) (block X k (p+4^k)) (block X k (p+2*4^k))
      (block X k (p+3*4^k))

theorem block_linear (X : ℕ → E) (L : E →ₗ[ℝ] ℝ) (k p : ℕ)
    (h : ∀ i, p ≤ i → i < p + 4^k → L (X i) = 1) :
    L (block X k p) = 1 := by
  induction k generalizing p with
  | zero => exact h p le_rfl (by simp)
  | succ k ih =>
    rw [pow_succ] at h
    simp only [block,avg,map_smul,map_add,smul_eq_mul]
    rw [ih p (by intros; apply h <;> omega), ih (p+4^k) (by intros; apply h <;> omega),
      ih (p+2*4^k) (by intros; apply h <;> omega), ih (p+3*4^k) (by intros; apply h <;> omega)]
    norm_num

theorem block_cross (X : ℕ → E) (k p q : ℕ) (sep : p+4^k ≤ q)
    (order : ∀ i j, p ≤ i → i < j → j < q+4^k → N.comm (X i) (X j) = 1 + N.extra (X i) (X j)) :
    N.comm (block X k p) (block X k q) = 1 + N.extra (block X k p) (block X k q) := by
  apply sub_eq_iff_eq_add.mp
  apply block_linear X ((N.comm - N.extra) (block X k p)) k q
  intro j hj hj'
  apply block_linear X ((N.comm - N.extra).flip (X j)) k p
  intro i hi hi'
  exact sub_eq_iff_eq_add.mpr (order i j hi (by omega) hj')

/-- A bound for a finite block. No assumption outside that block. -/
theorem one_large (X : ℕ → E) (k p : ℕ)
    (ord : ∀ i j, p ≤ i → i < j → j < p+4^k → N.comm (X i) (X j) = 1 + N.extra (X i) (X j)) :
    ∃ i, p ≤ i ∧ i < p+4^k ∧ N.budget (block X k p) + (k:ℝ)/4 ≤ N.budget (X i) := by
  induction k generalizing p with
  | zero => exact ⟨p,le_rfl,by simp,by simp [block]⟩
  | succ k ih =>
    rw [pow_succ] at ord ⊢
    have npos : 0 < (4:ℕ)^k := by positivity
    have cross (a b : ℕ) (ha : p ≤ a) (hab : a+4^k ≤ b) (hb : b+4^k ≤ p+4^k*4) :
        N.comm (block X k a) (block X k b) = 1 + N.extra (block X k a) (block X k b) := by
      apply block_cross N X k a b hab
      intro i j hi hij hj
      exact ord i j (by omega) hij (by omega)
    have step := four N (block X k p) (block X k (p+4^k)) (block X k (p+2*4^k))
      (block X k (p+3*4^k)) (by apply cross <;> omega) (by apply cross <;> omega)
      (by apply cross <;> omega) (by apply cross <;> omega) (by apply cross <;> omega)
      (by apply cross <;> omega)
    rw [block]
    push_cast
    by_contra! bad
    have bound (q : ℕ) (hq : p ≤ q) (he : q+4^k ≤ p+4^k*4) :
        N.budget (block X k q) < N.budget (avg (block X k p) (block X k (p+4^k))
          (block X k (p+2*4^k)) (block X k (p+3*4^k))) + 1/4 := by
      obtain ⟨i,hi,hj,hv⟩ := ih q (by
        intro i j h hj he'
        exact ord i j (by omega) hj (by omega))
      linarith only [hv, bad i (by omega) (by omega)]
    linarith only [step, bound p le_rfl (by omega), bound (p+4^k) (by omega) (by omega),
      bound (p+2*4^k) (by omega) (by omega), bound (p+3*4^k) (by omega) (by omega)]

def Ordered (Q : Noise E) (X : ℕ → E) :=
  ∀ i j, i < j → Q.comm (X i) (X j) = 1 + Q.extra (X i) (X j)

theorem subsequence (X : ℕ → E) (ord : Ordered N X) (e : ℕ → ℕ) (he : StrictMono e)
    (k : ℕ) : ∃ i < 4^k, (k:ℝ)/4 ≤ N.budget (X (e i)) := by
  obtain ⟨i,_,hi,hv⟩ := one_large N (X ∘ e) k 0 (fun i j _ h _ => ord _ _ (he h))
  rw [zero_add] at hi
  exact ⟨i, hi, le_trans (le_add_of_nonneg_left (budget_nonneg N _)) hv⟩

/-- In every fixed finite-variance preparation the normalized combined cost
eventually exceeds every threshold, not merely along a subsequence. -/
theorem grows (X : ℕ → E) (ord : Ordered N X) :
    Tendsto (fun i => N.budget (X i)) atTop atTop := by
  refine tendsto_atTop.2 (fun b => ?_)
  by_contra bad
  have often : ∃ᶠ i in atTop, N.budget (X i) < b := by
    simpa only [Filter.Frequently,not_lt] using bad
  obtain ⟨e,he,h⟩ := extraction_of_frequently_atTop often
  obtain ⟨k,hk⟩ := exists_nat_gt (4*b)
  obtain ⟨i,_,hi⟩ := subsequence N X ord e he k
  linarith only [hk,hi,h i]

theorem grows_noise (X : ℕ → E) (ord : Ordered N X) {M : ℝ}
    (bound : ∀ i, N.extra (X i) (X i) ≤ M) :
    Tendsto (fun i => N.var (X i)) atTop atTop := by
  refine tendsto_atTop.2 (fun b => ?_)
  filter_upwards [(grows N X ord).eventually (eventually_ge_atTop (b+M/2))] with i hi
  unfold Noise.budget at hi
  linarith only [hi,bound i]

def vis (t x : ℝ) := exp (-(t^2 * x)/2)

theorem visibility (X : ℕ → E) (ord : Ordered N X) {M : ℝ}
    (bound : ∀ i, N.extra (X i) (X i) ≤ M) (t : ℕ → ℝ)
    {h : ℝ} (hp : 0 < h) (ht : ∀ i, h ≤ |t i|) :
    Tendsto (fun i => vis (t i) (N.var (X i))) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_exp_neg_atTop_nhds_zero.comp
      ((grows_noise N X ord bound).const_mul_atTop (show 0 < h^2/2 by positivity))))
  · intro i
    exact (exp_pos _).le
  · intro i
    simp only [vis,Function.comp_apply,exp_le_exp]
    have sq : h^2 ≤ (t i)^2 := by simpa using pow_le_pow_left₀ hp.le (ht i) 2
    linarith only [mul_le_mul_of_nonneg_right sq (show 0 ≤ N.var (X i) from N.nonneg _)]

/-- Distinguishability of the single qubit under two source settings.
q includes half the difference of the source phases per unit coupling.
r accounts for loss from earlier probes. -/
def distinguish (q t v r : ℝ) := |sin (q*t)| * vis t v * r

theorem sensitivity (q t v r : ℝ) (hv : 0 ≤ v) (hr : |r| ≤ 1) :
    v * (distinguish q t v r)^2 ≤ q^2 * exp (-1) := by
  have hsin : |sin (q*t)|^2 ≤ (q*t)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (show |sin (q*t)| ≤ |q*t| from abs_sin_le_abs) 2
  have he : vis t v ^ 2 = exp (-(t^2*v)) := by
    rw [vis, sq, ← exp_add]
    congr 1
    ring
  have hr' : r^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hr 2
  have peak : t^2*v*exp (-(t^2*v)) ≤ exp (-1) := by
    calc
      _ ≤ exp (t^2*v-1) * exp (-(t^2*v)) := by
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        linarith only [add_one_le_exp (t^2*v-1)]
      _ = _ := by rw [← exp_add]; congr 1; ring
  unfold distinguish
  rw [mul_pow,mul_pow,he]
  calc
    _ ≤ v * ((q*t)^2 * exp (-(t^2*v)) * 1) := by gcongr
    _ = q^2 * (t^2*v * exp (-(t^2*v))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left peak (sq_nonneg _)

theorem vanishes (X : ℕ → E) (ord : Ordered N X) (q : ℝ) {M : ℝ}
    (bound : ∀ i, N.extra (X i) (X i) ≤ M)
    (t r : ℕ → ℝ) (hr : ∀ i, |r i| ≤ 1) :
    Tendsto (fun i => distinguish q (t i) (N.var (X i)) (r i)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hp : 0 < ε^2 := sq_pos_of_pos hε
  filter_upwards [(grows_noise N X ord bound).eventually (eventually_gt_atTop (q^2*exp (-1)/ε^2))]
    with i hi
  rw [Real.dist_eq, sub_zero]
  by_contra! bad
  have hi' := (div_lt_iff₀ hp).mp hi
  have large := pow_le_pow_left₀ hε.le bad 2
  rw [sq_abs] at large
  exact (not_lt.mpr (le_trans (mul_le_mul_of_nonneg_left large (N.nonneg (X i)))
    (sensitivity q (t i) (N.var (X i)) (r i) (N.nonneg _) (hr i)))) hi'

/-- A finite number of windows can clear a fixed contrast threshold.
Only the ordering in the selected subfamily is used. -/
theorem finite_readout (X : ℕ → E) (k : ℕ) (q ε : ℝ) (t r : ℕ → ℝ)
    {M : ℝ} (bound : ∀ i < 4^k, N.extra (X i) (X i) ≤ M)
    (ord : ∀ i j, i < j → j < 4^k → N.comm (X i) (X j) = 1 + N.extra (X i) (X j))
    (hr : ∀ i < 4^k, |r i| ≤ 1)
    (hg : ∀ i < 4^k, ε^2 ≤ (distinguish q (t i) (N.var (X i)) (r i))^2) :
    ((k:ℝ)-2*M)*ε^2 ≤ 4*q^2*exp (-1) := by
  obtain ⟨i,_,hi,hv⟩ := one_large N X k 0 (by simpa using ord)
  rw [zero_add] at hi
  have hl : (k:ℝ)/4-M/2 ≤ N.var (X i) := by
    have u := budget_nonneg N (block X k 0)
    unfold Noise.budget at hv
    unfold Noise.budget at u
    linarith only [u,hv,bound i hi]
  have hs := (mul_le_mul hl (hg i hi) (sq_nonneg _) (N.nonneg _)).trans
    (sensitivity q (t i) (N.var (X i)) (r i) (N.nonneg _) (hr i hi))
  linarith only [hs]

/-- Inverse total squared coupling, after normalizing the overlap
with the source direction to one. -/
def wt (Q : Noise E) (x : E) : ℝ := (1 + Q.extra x x)⁻¹

theorem wt_pos (x : E) : 0 < wt N x :=
  inv_pos.mpr (by linarith [N.cost x])

theorem wt_le (x : E) : wt N x ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [N.cost x])

def pool (X : ℕ → E) (s : Finset ℕ) :=
  (∑ i ∈ s, wt N (X i))⁻¹ • ∑ i ∈ s, wt N (X i) • X i

theorem pool_const (X : ℕ → E) {s : Finset ℕ} (hs : 1 ≤ ∑ i ∈ s, wt N (X i))
    (L : E →ₗ[ℝ] ℝ) (h : ∀ i ∈ s, L (X i) = 1) : L (pool N X s) = 1 := by
  rw [pool,map_smul,map_sum,smul_eq_mul]
  simp only [map_smul,smul_eq_mul]
  rw [show (∑ i ∈ s, wt N (X i)*L (X i)) = ∑ i ∈ s, wt N (X i) from
    Finset.sum_congr rfl (fun i hi => by rw [h i hi,mul_one])]
  exact inv_mul_cancel₀ (by linarith)

theorem pool_le (X : ℕ → E) {s : Finset ℕ} (hs : 1 ≤ ∑ i ∈ s, wt N (X i))
    (L : E →ₗ[ℝ] ℝ) (C : ℝ) (h : ∀ i ∈ s, L (X i) ≤ C) : L (pool N X s) ≤ C := by
  rw [pool,map_smul,map_sum,smul_eq_mul,inv_mul_le_iff₀ (by linarith),
    Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [map_smul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (h i hi) (wt_pos N _).le

theorem pool_budget (X : ℕ → E) {s : Finset ℕ} (hs : 1 ≤ ∑ i ∈ s, wt N (X i))
    {V : ℝ} (hV : 0 ≤ V) (low : ∀ i ∈ s, N.var (X i) ≤ V)
    (ord : ∀ i ∈ s, ∀ j ∈ s, i < j → N.comm (X i) (X j) = 1 + N.extra (X i) (X j)) :
    N.budget (pool N X s) ≤ 2*V := by
  have cv : N.var (pool N X s) ≤ V := by
    apply pool_le N X hs (N.pair (pool N X s)) V
    intro j hj
    apply pool_le N X hs (N.pair.flip (X j)) V
    intro i hi
    change N.pair (X i) (X j) ≤ V
    have e := N.nonneg (X i-X j)
    simp only [map_sub,LinearMap.sub_apply,N.covSym (X j) (X i)] at e
    have a := low i hi
    have b := low j hj
    unfold Noise.var at a b
    linarith only [e,a,b]
  have off : ∀ i ∈ s, ∀ j ∈ s, i < j → N.extra (X i) (X j) ≤ 2*V-1 := by
    intro i hi j hj hij
    have a := low i hi
    have b := low j hj
    unfold Noise.var at a b
    linarith only [a,b,ord i hi j hj hij,N.uncertainty (X i) (X j)]
  have ex : N.extra (pool N X s) (pool N X s) ≤ 2*V := by
    apply pool_le N X hs (N.extra (pool N X s)) (2*V)
    intro j hj
    rw [pool,map_smul,LinearMap.smul_apply,smul_eq_mul,map_sum,LinearMap.sum_apply,
      inv_mul_le_iff₀ (by linarith)]
    calc
      _ ≤ ∑ i ∈ s, (wt N (X i)*(2*V-1) + if i=j then (1:ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
        by_cases e : i = j
        · subst i
          rw [ite_eq_left rfl]
          have h : wt N (X j) * (1+N.extra (X j) (X j)) = 1 :=
            inv_mul_cancel₀ (by linarith [N.cost (X j)])
          linarith only [h,mul_nonneg (wt_pos N (X j)).le hV]
        · rw [ite_eq_right e,add_zero]
          apply mul_le_mul_of_nonneg_left _ (wt_pos N _).le
          rcases lt_or_gt_of_ne e with h | h
          · exact off i hi j hj h
          · rw [N.sym]
            exact off j hj i hi h
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        simp only [Finset.sum_ite_eq',ite_eq_left hj]
        linarith only [hs]
  unfold Noise.budget
  linarith only [cv,ex]

/-- A cut every two units gives blocks of mass at least one. -/
theorem cuts (w : ℕ → ℝ) (hu : ∀ i, w i ≤ 1) (n m : ℕ)
    (wide : 2*(m:ℝ) ≤ ∑ i ∈ Finset.range n, w i) :
    ∃ p : ℕ → ℕ, (∀ j ≤ m, p j ≤ n) ∧
      (∀ i j, i ≤ j → j ≤ m → p i ≤ p j) ∧
      ∀ j < m, 1 ≤ ∑ i ∈ Finset.Ico (p j) (p (j+1)), w i := by
  classical
  let W (a : ℕ) := ∑ i ∈ Finset.range a, w i
  have ex (j : ℕ) : ∃ a, 2*((min j m : ℕ):ℝ) ≤ W a := by
    refine ⟨n,le_trans ?_ wide⟩
    gcongr
    exact min_le_right _ _
  let p := fun j => Nat.find (ex j)
  have right (j : ℕ) (hj : j ≤ m) : 2*(j:ℝ) ≤ W (p j) := by
    have h : 2*((min j m : ℕ):ℝ) ≤ W (p j) := Nat.find_spec (ex j)
    rw [min_eq_left hj] at h
    exact h
  have step (i j : ℕ) (h : i ≤ j) (hj : j ≤ m) : p i ≤ p j := by
    apply Nat.find_min' (ex i)
    apply le_trans _ (right j hj)
    gcongr
    exact le_trans (min_le_left i m) h
  refine ⟨p,?_,step,?_⟩
  · intro j hj
    apply Nat.find_min' (ex j)
    simpa only [min_eq_left hj] using (show 2*(j:ℝ) ≤ W n from
      le_trans (by gcongr) wide)
  · intro j hj
    have left : W (p j) ≤ 2*(j:ℝ)+1 := by
      cases e : p j with
      | zero => simp [W]; positivity
      | succ a =>
        have below : ¬ 2*((min j m : ℕ):ℝ) ≤ W a :=
          Nat.find_min (ex j) (show a < p j by omega)
        rw [min_eq_left hj.le] at below
        unfold W at below ⊢
        rw [Finset.sum_range_succ]
        linarith [hu a]
    have last := right (j+1) hj
    push_cast at last
    unfold W at left last
    rw [Finset.sum_Ico_eq_sub _ (step j (j+1) (by omega) hj)]
    linarith only [left,last]

/-- Total inverse squared coupling is bounded even with arbitrarily
many auxiliary directions and arbitrarily uneven weights. -/
theorem inverse_budget (X : ℕ → E) {V : ℝ} (hV : 0 ≤ V) (k n : ℕ)
    (hk : 8*V < (k:ℝ)) (low : ∀ i < n, N.var (X i) ≤ V)
    (ord : ∀ i j, i < j → j < n → N.comm (X i) (X j) = 1 + N.extra (X i) (X j)) :
    (∑ i ∈ Finset.range n, wt N (X i)) < 2*((4^k : ℕ):ℝ) := by
  by_contra! wide
  obtain ⟨p,pend,mono,heavy⟩ := cuts (fun i => wt N (X i)) (fun i => wt_le N _) n (4^k) wide
  let s (j : ℕ) := Finset.Ico (p j) (p (j+1))
  let Y (j : ℕ) := pool N X (s j)
  have small (j : ℕ) (hj : j < 4^k) (i : ℕ) (hi : i ∈ s j) : i < n :=
    lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 (pend (j+1) hj)
  have cross (i j : ℕ) (_hp : 0 ≤ i) (h : i < j) (he : j < 0+4^k) :
      N.comm (Y i) (Y j) = 1 + N.extra (Y i) (Y j) := by
    rw [zero_add] at he
    apply sub_eq_iff_eq_add.mp
    apply pool_const N X (heavy j he) ((N.comm - N.extra) (Y i))
    intro b hb
    apply pool_const N X (heavy i (h.trans he)) ((N.comm-N.extra).flip (X b))
    intro a ha
    have sep := lt_of_lt_of_le (Finset.mem_Ico.mp ha).2
      ((mono (i+1) j h he.le).trans (Finset.mem_Ico.mp hb).1)
    exact sub_eq_iff_eq_add.mpr (ord a b sep (small j he b hb))
  obtain ⟨i,_,hi,hc⟩ := one_large N Y k 0 cross
  rw [zero_add] at hi
  have cap : N.budget (Y i) ≤ 2*V :=
    pool_budget N X (heavy i hi) hV (fun j hj => low j (small i hi j hj))
      (fun a _ b hb hab => ord a b hab (small i hi b hb))
  linarith only [hc,cap,hk,budget_nonneg N (block Y k 0)]

/-- Two-window witness. Within-product variances may already be
averaged over a separable ensemble. r and s are squared commutator
responses divided by the respective within-product variances. -/
theorem row_bound {r s d w : ℝ} (hw : 0 ≤ w) (hr : r ≤ 4*d) (hs : s ≤ 4*d)
    (pair : r*s ≤ 4*w^2) : r+s ≤ 4*d+2*w := by
  rcases le_or_gt r (2*w) with a | a
  · linarith
  have b : s ≤ 2*w := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr a) (sub_pos.mpr h)]
  linarith

theorem witness {ι : Type*} [Fintype ι] (r s d w : ι → ℝ) (V W D : ℝ)
    (pos : ∀ a, 0 ≤ w a) (unit : ∑ a, w a = 1) (source : ∑ a, d a ≤ D)
    (hr : ∀ a, r a ≤ 4*d a) (hs : ∀ a, s a ≤ 4*d a)
    (pair : ∀ a, r a*s a ≤ 4*(w a)^2)
    (hV : 0 < V) (hW : 0 < W)
    (one : 1 ≤ V * ∑ a, r a) (two : 1 ≤ W * ∑ a, s a) :
    4 ≤ (V+W) * (4*D+2) := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun a _ => row_bound (pos a) (hr a) (hs a) (pair a))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,unit] at h
  have u : 1/V ≤ ∑ a, r a := (div_le_iff₀ hV).mpr (by linarith only [one])
  have v : 1/W ≤ ∑ a, s a := (div_le_iff₀ hW).mpr (by linarith only [two])
  have t : 1/V+1/W ≤ 4*D+2 := by linarith only [source,u,v,h]
  calc
    4 ≤ (V+W)*(1/V+1/W) := by
      field_simp
      nlinarith [sq_nonneg (V-W)]
    _ ≤ _ := mul_le_mul_of_nonneg_left t (by positivity)

theorem violates :
    ((1:ℝ)/10+1/10)*(4*(25/9)+2) < 4 := by norm_num

open Matrix

/-- Missing dimensions of any symmetric real matrix cost at least one
unit each in squared Frobenius distance from the identity. -/
theorem lost_rank {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (h : R.IsHermitian) :
    (n:ℝ) ≤ (R.rank:ℝ) + ((R-1)*(R-1)).trace := by
  let U := Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) h.eigenvectorUnitary
  have tr (D : Matrix (Fin n) (Fin n) ℝ) : (U D).trace = D.trace := by
    unfold U
    rw [Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,h.eigenvectorUnitary.property.1,one_mul]
  let D : Matrix (Fin n) (Fin n) ℝ := diagonal h.eigenvalues
  have spec : R = U D := by simpa [U,D,Function.comp_def] using h.spectral_theorem
  have dist : ((R-1)*(R-1)).trace = ∑ i, (h.eigenvalues i - 1)^2 := by
    have diff : R-1 = U (D-1) := by rw [map_sub,map_one,← spec]
    rw [diff, ← map_mul, tr]
    have eq : D - 1 = diagonal (fun i => h.eigenvalues i - 1) := by
      rw [← Matrix.diagonal_sub,Matrix.diagonal_one]
    rw [eq,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
    simp only [sq]
  rw [dist,h.rank_eq_card_non_zero_eigs,Fintype.card_subtype,← Finset.sum_boole,
    ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : Fin n, (1:ℝ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      by_cases e : h.eigenvalues i = 0
      · simp [e]
      · rw [ite_eq_left e]
        exact le_add_of_nonneg_right (sq_nonneg _)

theorem dimension {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (h : R.IsHermitian)
    (w : Fin n → ℝ) (V B : ℝ) (pos : ∀ i, 0 ≤ w i) (bound : ∑ i, w i ≤ B)
    (diagR : ∀ i, R i i = 1)
    (cross : ∀ i j, i ≠ j → (R i j)^2 ≤ (2*V)^2 * w i * w j) :
    (n:ℝ) ≤ (R.rank:ℝ) + (2*V)^2 * B^2 := by
  refine (lost_rank R h).trans (add_le_add_right ?_ _)
  have hw := Finset.sum_nonneg (s := Finset.univ) (fun i _ => pos i)
  calc
    _ ≤ ∑ i, ∑ j, (2*V)^2 * w i * w j := by
      rw [Matrix.trace]
      apply Finset.sum_le_sum
      intro i _
      rw [Matrix.diag_apply,Matrix.mul_apply]
      apply Finset.sum_le_sum
      intro j _
      rcases eq_or_ne i j with e | e
      · subst j
        simp only [Matrix.sub_apply,Matrix.one_apply_eq,diagR,sub_self,mul_zero]
        exact mul_nonneg (mul_nonneg (sq_nonneg _) (pos i)) (pos i)
      · have sym : R j i = R i j := by simpa using h.apply i j
        rw [Matrix.sub_apply,Matrix.sub_apply,Matrix.one_apply_ne e,Matrix.one_apply_ne e.symm,
          sub_zero,sub_zero,sym,← sq]
        exact cross i j e
    _ = (2*V)^2 * (∑ i, w i)^2 := by
      simp_rw [← Finset.mul_sum,← Finset.sum_mul,← Finset.mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw bound 2) (sq_nonneg _)

def gramMatrix (X : ℕ → E) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (√(wt N (X i)) * √(wt N (X j))) * (1 + N.extra (X i) (X j))

theorem rank_floor (X : ℕ → E) {V : ℝ} (hV : 0 ≤ V) (k n : ℕ)
    (hk : 8*V < (k:ℝ)) (low : ∀ i < n, N.var (X i) ≤ V)
    (ord : ∀ i j, i < j → j < n → N.comm (X i) (X j) = 1 + N.extra (X i) (X j)) :
    (n:ℝ) ≤ ((gramMatrix N X n).rank:ℝ) + (2*V)^2 * (2*((4^k:ℕ):ℝ))^2 := by
  have sym : (gramMatrix N X n).IsHermitian := by
    ext i j
    simp only [conjTranspose_apply,star_trivial,gramMatrix,Matrix.of_apply]
    rw [N.sym (X j) (X i),mul_comm (√(wt N (X j))) _]
  have mass := inverse_budget N X hV k n hk low ord
  rw [← Fin.sum_univ_eq_sum_range] at mass
  apply dimension _ sym (fun i => wt N (X i)) V _ (fun i => (wt_pos N _).le) mass.le
  · intro i
    simp only [gramMatrix,Matrix.of_apply,← sq,Real.sq_sqrt (wt_pos N _).le]
    exact inv_mul_cancel₀ (by linarith [N.cost (X i)])
  · intro i j ne
    have commute (a b : Fin n) : |N.comm (X a) (X b)| ≤ 2*V := by
      have e := low a a.isLt
      have f := low b b.isLt
      unfold Noise.var at e f
      exact abs_le.mpr ⟨by linarith only [e,f,N.uncertainty (X b) (X a), N.skew (X a) (X b)],
        by linarith only [e,f,N.uncertainty (X a) (X b)]⟩
    have small : |1 + N.extra (X i) (X j)| ≤ 2*V := by
      rcases lt_or_gt_of_ne ne with e | e
      · rw [← ord i j e j.isLt]
        exact commute i j
      · rw [N.sym,← ord j i e i.isLt]
        exact commute j i
    have ss := pow_le_pow_left₀ (abs_nonneg _) small 2
    rw [sq_abs] at ss
    simp only [gramMatrix,Matrix.of_apply,mul_pow,Real.sq_sqrt (wt_pos N _).le]
    linarith only [mul_le_mul_of_nonneg_left ss (mul_nonneg (wt_pos N (X i)).le
      (wt_pos N (X j)).le)]

theorem coupling_floor (X : ℕ → E) {V : ℝ} (hV : 0 ≤ V) (k n : ℕ)
    (hk : 8*V < (k:ℝ)) (low : ∀ i < n, N.var (X i) ≤ V)
    (ord : ∀ i j, i < j → j < n → N.comm (X i) (X j) = 1 + N.extra (X i) (X j)) :
    (n:ℝ)^2 ≤ (∑ i ∈ Finset.range n, (1+N.extra (X i) (X i))) * (2*((4^k:ℕ):ℝ)) := by
  have pw (i : ℕ) : 0 < 1 + N.extra (X i) (X i) := by linarith [N.cost (X i)]
  have e := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range n)
    (r := fun _ => (1:ℝ)) (f := fun i => 1 + N.extra (X i) (X i)) (g := fun i => wt N (X i))
    (fun i _ => (pw i).le) (fun i _ => (wt_pos N _).le)
    (fun i _ => by rw [one_pow,wt,mul_inv_cancel₀ (pw i).ne'])
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at e
  exact e.trans (mul_le_mul_of_nonneg_left (inverse_budget N X hV k n hk low ord).le
    (Finset.sum_nonneg fun i _ => (pw i).le))

/-- Pass from a normalized linear response to the reciprocal-variance
row appearing in the separability inequality. Zero response is allowed. -/
def precisionShare (z v : ℝ) := z^2 / v

theorem share_bound {z v d : ℝ} (hv : 0 ≤ v) (hd : 0 ≤ d) (h : z^2 ≤ 4*d*v) :
    precisionShare z v ≤ 4*d := by
  rcases hv.eq_or_lt with e | e
  · simp [precisionShare,← e,hd]
  exact (div_le_iff₀ e).mpr h

theorem share_pair {z y v b w : ℝ} (hv : 0 ≤ v) (hb : 0 ≤ b)
    (h : (z*y)^2 ≤ 4*w^2*v*b) :
    precisionShare z v * precisionShare y b ≤ 4*w^2 := by
  rcases hv.eq_or_lt with e | e
  · simp [precisionShare,← e]; positivity
  rcases hb.eq_or_lt with f | f
  · simp [precisionShare,← f]; positivity
  rw [precisionShare,precisionShare,div_mul_div_comm,div_le_iff₀ (mul_pos e f),← mul_pow]
  linarith only [h]

theorem share_sum {ι : Type*} [Fintype ι] (z v : ι → ℝ) (V : ℝ)
    (pos : ∀ a, 0 ≤ v a) (zero : ∀ a, v a = 0 → z a = 0)
    (signal : ∑ a, z a = 1) (cost : ∑ a, v a ≤ V) :
    1 ≤ V * ∑ a, precisionShare (z a) (v a) := by
  have nn (a : ι) : 0 ≤ precisionShare (z a) (v a) := div_nonneg (sq_nonneg _) (pos a)
  have sq (a : ι) : z a ^ 2 ≤ v a * precisionShare (z a) (v a) := by
    rcases (pos a).eq_or_lt with e | e
    · simp [zero a e.symm,← e]
    · rw [precisionShare,mul_div_cancel₀ _ e.ne']
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun a _ => pos a) (fun a _ => nn a) (fun a _ => sq a)
  rw [signal,one_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_right cost (Finset.sum_nonneg (fun a _ => nn a)))

theorem two_window_separable {ι : Type*} [Fintype ι] (z y v b d w : ι → ℝ) (V W D : ℝ)
    (pos : ∀ a, 0 ≤ w a) (unit : ∑ a, w a = 1) (source : ∑ a, d a ≤ D)
    (hv : ∀ a, 0 ≤ v a) (hb : ∀ a, 0 ≤ b a) (hd : ∀ a, 0 ≤ d a)
    (hr : ∀ a, z a^2 ≤ 4*d a*v a) (hs : ∀ a, y a^2 ≤ 4*d a*b a)
    (pair : ∀ a, (z a*y a)^2 ≤ 4*(w a)^2*v a*b a)
    (hV : 0 < V) (hW : 0 < W) (vz : ∑ a, v a ≤ V) (byy : ∑ a, b a ≤ W)
    (one : ∑ a, z a = 1) (two : ∑ a, y a = 1) :
    4 ≤ (V+W) * (4*D+2) := by
  have zero {u t f : ℝ} (h : u^2 ≤ 4*f*t) (he : t = 0) : u = 0 := by
    rw [he,mul_zero] at h
    nlinarith
  exact witness (fun a => precisionShare (z a) (v a)) (fun a => precisionShare (y a) (b a))
    d w V W D pos unit source
    (fun a => share_bound (hv a) (hd a) (hr a))
    (fun a => share_bound (hb a) (hd a) (hs a))
    (fun a => share_pair (hv a) (hb a) (pair a)) hV hW
    (share_sum z v V hv (fun a => zero (hr a)) one vz)
    (share_sum y b W hb (fun a => zero (hs a)) two byy)

end
end ClockTimelike

#print axioms ClockTimelike.budget_nonneg
#print axioms ClockTimelike.split
#print axioms ClockTimelike.diag
#print axioms ClockTimelike.gram
#print axioms ClockTimelike.contrast
#print axioms ClockTimelike.four
#print axioms ClockTimelike.block_linear
#print axioms ClockTimelike.block_cross
#print axioms ClockTimelike.one_large
#print axioms ClockTimelike.subsequence
#print axioms ClockTimelike.grows
#print axioms ClockTimelike.grows_noise
#print axioms ClockTimelike.visibility
#print axioms ClockTimelike.sensitivity
#print axioms ClockTimelike.vanishes
#print axioms ClockTimelike.finite_readout
#print axioms ClockTimelike.wt_pos
#print axioms ClockTimelike.wt_le
#print axioms ClockTimelike.pool_const
#print axioms ClockTimelike.pool_le
#print axioms ClockTimelike.pool_budget
#print axioms ClockTimelike.cuts
#print axioms ClockTimelike.inverse_budget
#print axioms ClockTimelike.row_bound
#print axioms ClockTimelike.witness
#print axioms ClockTimelike.violates
#print axioms ClockTimelike.lost_rank
#print axioms ClockTimelike.dimension
#print axioms ClockTimelike.rank_floor
#print axioms ClockTimelike.coupling_floor
#print axioms ClockTimelike.share_bound
#print axioms ClockTimelike.share_pair
#print axioms ClockTimelike.share_sum
#print axioms ClockTimelike.two_window_separable
