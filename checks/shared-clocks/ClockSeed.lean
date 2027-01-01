import Mathlib

/-! A reversible seed and the resources for spreading its phase.
See CLOCK_SEED.md for the probability model and its scope. -/
namespace ClockSeed
noncomputable section

/-- A local winding index. Each finite odd product P can reach its
coincidence. P varies with the number of independent rotor periods. -/
def meet (P n : ℕ) := P ∣ 2*n+1

theorem first_meeting (m : ℕ) :
    meet (2*m+1) m ∧ ∀ n < m, ¬ meet (2*m+1) n := by
  refine ⟨dvd_refl _, ?_⟩
  intro n hn hd
  have := Nat.le_of_dvd (by omega : 0 < 2*n+1) hd
  omega

theorem meeting_repeats (m k : ℕ) : meet (2*m+1) (m + (2*m+1)*k) := by
  exact ⟨2*k+1, by ring⟩

theorem no_common_meeting (P : ℕ → ℕ) (hu : ∀ B, ∃ i, B < P i) :
    ¬ ∃ n, ∀ i, meet (P i) n := by
  rintro ⟨n,h⟩
  obtain ⟨i,hi⟩ := hu (2*n+1)
  exact (not_le.mpr hi) (Nat.le_of_dvd (by omega) (h i))

/-- A child retains its masks and overwrites one sign. -/
def gate (parent masks ready : Bool) : Bool := (parent ^^ masks) ^^ ready

theorem reversible_gate : ∀ p m z : Bool, gate p m (gate p m z) = z := by decide

theorem read_gate : ∀ p m z : Bool, m ^^ gate p m z = p ^^ z := by decide

/-- One generation of the probability of having at least one active descendant. -/
def grow (q s : ℝ) := 1-(1-q*s)^2
def survive (q : ℝ) := max 0 ((2*q-1)/q^2)

theorem fixed_growth (q s : ℝ) (hs : 0 < s) (h : grow q s = s) :
    2*q > 1 ∧ s = (2*q-1)/q^2 := by
  unfold grow at h
  have hq : q ≠ 0 := by intro hz; rw [hz] at h; linarith
  have he : s*q^2 = 2*q-1 := by
    apply mul_left_cancel₀ hs.ne'
    linarith
  exact ⟨by nlinarith [mul_pos hs (sq_pos_of_ne_zero hq)], (eq_div_iff (pow_ne_zero 2 hq)).mpr he⟩

theorem survival_floor (q s : ℝ) (hq : 1/2 < q) (h1 : q ≤ 1)
    (hs : survive q ≤ s) (ht : s ≤ 1) :
    0 < survive q ∧ survive q ≤ grow q s := by
  have hp : 0 < q := by linarith
  have hh : 0 < (2*q-1)/q^2 := div_pos (by linarith) (by positivity)
  unfold survive at *
  rw [max_eq_right hh.le] at hs ⊢
  let L := (2*q-1)/q^2
  have he : grow q L = L := by
    unfold grow L
    field_simp
    ring
  have hi : 0 ≤ 1 - q*s := by nlinarith
  have hj : 1-q*s ≤ 1-q*L := by
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hs hp.le) _
  refine ⟨hh, le_trans (le_of_eq he.symm) ?_⟩
  exact sub_le_sub_left (pow_le_pow_left₀ hi hj 2) 1

/-- For two independent branch records, m and n are the combined posterior
means with the relative sign unchanged or reversed. The factors 1±xy
are the joint probabilities relative to the product measure. -/
def joined (x y m n : ℝ) := ((1+x*y)*m^2 + (1-x*y)*n^2)/2

theorem point_upper (x y m n : ℝ) (hx : x^2 ≤ 1) (hy : y^2 ≤ 1)
    (hm : (1+x*y)*m = x+y) (hn : (1-x*y)*n = x-y) :
    joined x y m n ≤ x^2 + y^2 - x^2*y^2 := by
  have h : 0 ≤ 1-x^2*y^2 := by nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg y)]
  have hp : (1+x*y)*m^2 = (x+y)*m := by linear_combination m * hm
  have hq : (1-x*y)*n^2 = (x-y)*n := by linear_combination n * hn
  unfold joined
  rw [hp,hq]
  rcases h.eq_or_lt with he|he
  · have hc : x*y = 1 ∨ x*y = -1 := by
      have : (x*y-1)*(x*y+1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1|h1
      · left; linarith
      · right; linarith
    rcases hc with h1|h1
    · rw [h1] at hm hn
      have hu : x = y := by linarith
      rw [← hu] at hm h1 ⊢
      rw [show m = x by linarith]
      nlinarith [congrArg (fun t : ℝ => t^2) h1]
    · rw [h1] at hm hn
      have hu : y = -x := by linarith
      rw [hu] at hn h1 ⊢
      rw [show n = x by linarith]
      nlinarith [congrArg (fun t : ℝ => t^2) h1]
  · apply le_of_mul_le_mul_left _ he
    have hq' := mul_nonneg (mul_nonneg (sq_nonneg x) (sq_nonneg y))
      (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))
    linear_combination (x+y)*(1-x*y)/2 * hm + (x-y)*(1+x*y)/2 * hn + hq'

theorem point_lower (x y m n z : ℝ) (hx : x^2 ≤ 1) (hy : y^2 ≤ 1)
    (hm : (1+x*y)*m = x+y) (hn : (1-x*y)*n = x-y) :
    2*z*(x^2+y^2) - (x^2+y^2+2*x^2*y^2) ≤ z^2 * joined x y m n := by
  have hp := mul_nonneg (show 0 ≤ 1+x*y by nlinarith [sq_nonneg (x+y)])
    (sq_nonneg (z*m-(x+y)))
  have hq := mul_nonneg (show 0 ≤ 1-x*y by nlinarith [sq_nonneg (x-y)])
    (sq_nonneg (z*n-(x-y)))
  unfold joined
  linear_combination hp/2 + hq/2 - z*(x+y)*hm - z*(x-y)*hn

def lo (k x : ℝ) := 2*(k*x)/(1+k*x)
def hi (k x : ℝ) := 2*(k*x)-(k*x)^2

/-- The same two bounds follow after mixing over arbitrary finite
observation distributions. Only the second moments enter. -/
theorem population {ι : Type} [Fintype ι] (w X Y M N : ι → ℝ) (k u : ℝ)
    (hk : 0 ≤ k*u) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, X i ^ 2 ≤ 1) (hy : ∀ i, Y i ^ 2 ≤ 1)
    (hm : ∀ i, (1+X i*Y i)*M i = X i+Y i)
    (hn : ∀ i, (1-X i*Y i)*N i = X i-Y i)
    (ha : (∑ i, w i * (X i ^ 2 + Y i ^ 2)) = 2*(k*u))
    (hb : (∑ i, w i * (X i ^ 2 * Y i ^ 2)) = (k*u)^2) :
    lo k u ≤ ∑ i, w i * joined (X i) (Y i) (M i) (N i) ∧
    (∑ i, w i * joined (X i) (Y i) (M i) (N i)) ≤ hi k u := by
  constructor
  · let z := 1+k*u
    have hz : 0 < z := by unfold z; linarith
    have hh : (∑ i, (2*z*(w i * (X i ^ 2 + Y i ^ 2)) -
        (w i * (X i ^ 2 + Y i ^ 2) + 2*(w i * (X i ^ 2 * Y i ^ 2))))) ≤
        ∑ i, z^2*(w i * joined (X i) (Y i) (M i) (N i)) := by
      apply Finset.sum_le_sum
      intro i _
      linear_combination mul_le_mul_of_nonneg_left
        (point_lower _ _ _ _ z (hx i) (hy i) (hm i) (hn i)) (hw i)
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, ha, hb] at hh
    apply (div_le_iff₀ hz).mpr
    apply le_of_mul_le_mul_left _ hz
    unfold z at *
    linarith
  · unfold hi
    rw [← ha, ← hb, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (point_upper _ _ _ _ (hx i) (hy i) (hm i) (hn i)) (hw i)

/-- Bounds apply to the mean squared posterior for the founder phase.
k = q θ² combines the availability q and sign bias θ. -/
structure Memory (k : ℝ) (x : ℕ → ℝ) : Prop where
  start : x 0 = 1
  range : ∀ n, 0 ≤ x n ∧ x n ≤ 1
  step : ∀ n, lo k (x n) ≤ x (n+1) ∧ x (n+1) ≤ hi k (x n)

theorem below {k : ℝ} {x : ℕ → ℝ} (h : Memory k x) (hk : 0 ≤ k) (n : ℕ) :
    x n ≤ (2*k)^n := by
  induction n with
  | zero => simp [h.start]
  | succ n ih =>
    have ht := (h.step n).2
    unfold hi at ht
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left ih hk, sq_nonneg (k*x n)]

theorem above {k : ℝ} {x : ℕ → ℝ} (h : Memory k x)
    (hk : 1/2 < k) (hu : k ≤ 1) (n : ℕ) :
    0 < (2*k-1)/k ∧ (2*k-1)/k ≤ x n := by
  have hp : 0 < k := by linarith
  refine ⟨div_pos (by linarith) hp, ?_⟩
  induction n with
  | zero => rw [h.start, div_le_iff₀ hp]; linarith
  | succ n ih =>
    refine le_trans ?_ (h.step n).1
    unfold lo
    rw [div_le_div_iff₀ hp (by have := (h.range n).1; positivity)]
    rw [div_le_iff₀ hp] at ih
    linarith

theorem critical {x : ℕ → ℝ} (h : Memory (1/2) x) (n : ℕ) :
    2 / ((n : ℝ)+2) ≤ x n ∧ x n ≤ 4 / ((n : ℝ)+4) := by
  induction n with
  | zero => rw [h.start]; norm_num
  | succ n ih =>
    have ht := h.range n
    have hz : 0 ≤ (n : ℝ) := by positivity
    obtain ⟨hl,hu⟩ := ih
    rw [div_le_iff₀ (by positivity)] at hl
    rw [le_div_iff₀ (by positivity)] at hu
    constructor
    · refine le_trans ?_ (h.step n).1
      unfold lo
      rw [Nat.cast_succ, div_le_div_iff₀ (by positivity) (by linarith)]
      linarith
    · refine le_trans (h.step n).2 ?_
      unfold hi
      rw [Nat.cast_succ, le_div_iff₀ (by positivity)]
      have hh : 0 ≤ (4-x n*((n : ℝ)+4))*(4-x n) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith [sq_nonneg (x n*((n : ℝ)+4)-4), sq_nonneg (x n), mul_nonneg hz hh]

open Filter Topology

theorem memory_vanishes {k : ℝ} {x : ℕ → ℝ} (h : Memory k x)
    (hk : 0 ≤ k) (ht : 2*k ≤ 1) : Tendsto x atTop (𝓝 0) := by
  rcases ht.eq_or_lt with h1|h1
  · have he : k = 1/2 := by linarith
    subst k
    have ht' : Tendsto (fun n : ℕ => (n : ℝ)+4) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact squeeze_zero (fun n => (h.range n).1) (fun n => (critical h n).2)
      (tendsto_const_nhds.div_atTop ht')
  · exact squeeze_zero (fun n => (h.range n).1) (below h hk)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) h1)

theorem survives_but_forgets (s x : ℕ → ℝ) (hs : s 0 = 1)
    (hu : ∀ n, s n ≤ 1) (hg : ∀ n, s (n+1) = grow (3/4) (s n))
    (hx : Memory (3/4 * (4/5)^2) x) :
    (∀ n, 8/9 ≤ s n) ∧ Tendsto x atTop (𝓝 0) := by
  refine ⟨?_, memory_vanishes hx (by norm_num) (by norm_num)⟩
  intro n
  have hv : survive (3/4) = 8/9 := by norm_num [survive]
  rw [← hv]
  induction n with
  | zero => rw [hs,hv]; norm_num
  | succ n ih =>
    rw [hg]
    exact (survival_floor _ _ (by norm_num) (by norm_num) ih (hu n)).2

theorem phase_survives {x : ℕ → ℝ} (hx : Memory (3/4 * (9/10)^2) x) (n : ℕ) :
    86/243 ≤ x n := by
  convert (above hx (by norm_num) (by norm_num) n).2 using 1
  norm_num

/-- If the founder sign and d distinct balanced decoders are independent
under the uniform reference ensemble, the remaining coordinates label γ.
A reversible evolution can align at most a fraction 2^(-d) of that ensemble. -/
theorem copies_bound {Ω γ : Type} [Fintype Ω] [Fintype γ] {d : ℕ}
    (view : Ω ≃ Bool × (Fin d → Bool) × γ) (U : Equiv.Perm Ω)
    (A : Finset Ω) (ha : ∀ x ∈ A, ∀ i, (view (U x)).2.1 i = (view (U x)).1) :
    A.card * 2^d ≤ Fintype.card Ω := by
  let f := fun x : ↥A => ((view (U x.val)).1, (view (U x.val)).2.2)
  have hin : Function.Injective f := by
    intro x y he
    have h1 := congrArg (fun a : Bool × γ => a.1) he
    have h2 := congrArg (fun a : Bool × γ => a.2) he
    unfold f at h1 h2
    dsimp only at h1 h2
    apply Subtype.ext
    apply U.injective
    apply view.injective
    refine Prod.ext h1 (Prod.ext ?_ h2)
    funext i
    rw [ha _ x.property, ha _ y.property, h1]
  have hc := Fintype.card_le_of_injective f hin
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] at hc
  rw [Fintype.card_congr view]
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]
  exact le_trans (Nat.mul_le_mul_right _ hc) (le_of_eq (by ring))

theorem seed_copy_ceiling (N P d a : ℕ) (ha : 0 < a)
    (hseed : N = a*P) (hcopy : a*2^d ≤ N) :
    2^d ≤ P := by
  rw [hseed] at hcopy
  exact Nat.le_of_mul_le_mul_left hcopy ha

theorem five_rotors {d : ℕ} (h : 2^d ≤ 3*5*7*11*13) : d ≤ 13 := by
  by_contra! hn
  have hh : 2^14 ≤ (2:ℕ)^d := Nat.pow_le_pow_right (by decide) hn
  omega

/-- For independent disjoint candidate regions, the chance all candidates
fail tends to zero. The factor s accounts for establishment after arrival. -/
theorem many_candidates (P s : ℝ) (hP : 1 ≤ P) (hs : 0 < s) (hu : s ≤ 1) :
    Tendsto (fun n : ℕ => (1-s/P)^n) atTop (𝓝 0) := by
  have hp : 0 < P := by linarith
  exact tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith)))
    (sub_lt_self _ (div_pos hs hp))

/-- A second layer must pay again if its record remains available
independently. The scalar entropy budget is in bits. -/
theorem persistence_budget {d : ℕ} (marginal conditional : Fin d → ℝ)
    (budget info : ℝ)
    (hb : ∑ i, (marginal i - conditional i) ≤ budget)
    (hi : ∀ i, info ≤ marginal i - conditional i) :
    d * info ≤ budget := by
  have h : ∑ _i : Fin d, info ≤ budget :=
    le_trans (Finset.sum_le_sum fun i _ => hi i) hb
  simpa using h

/-- An open aligned binding has w bath states, an open opposing one has
one, and the two closed orientations each have one. -/
def openChance (w : ℝ) := (w+1)/(w+3)
def fidelity (w : ℝ) := (w-1)/(w+1)

theorem binding_counts (w : ℝ) (hw : 1 ≤ w) :
    2*openChance w - 1 = (w-1)/(w+3) ∧
    2*openChance w*(fidelity w)^2 - 1 = (w^2-8*w-1)/((w+1)*(w+3)) := by
  have ha : 0 < w+1 := by linarith
  have hb : 0 < w+3 := by linarith
  unfold openChance fidelity
  constructor <;> field_simp <;> ring

theorem binding_threshold (w : ℝ) (hw : 1 ≤ w) :
    (1 < 2*openChance w ↔ 1 < w) ∧
    (1 < 2*openChance w*(fidelity w)^2 ↔ 4+Real.sqrt 17 < w) := by
  obtain ⟨h1,h2⟩ := binding_counts w hw
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)
  have ha : 0 < w+1 := by linarith
  have hb : 0 < w+3 := by linarith
  have hi : 4 < Real.sqrt 17 := by
    nlinarith [Real.sqrt_nonneg (17 : ℝ)]
  constructor
  · rw [← sub_pos, h1, lt_div_iff₀ hb]
    constructor <;> intro h <;> linarith
  · rw [← sub_pos, h2, lt_div_iff₀ (mul_pos ha hb)]
    have hv : 0 < w - 4 + Real.sqrt 17 := by linarith
    constructor
    · intro h
      by_contra! hm
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (show w-4-Real.sqrt 17 ≤ 0 by linarith) hv.le]
    · intro h
      nlinarith [mul_pos (show 0 < w-4-Real.sqrt 17 by linarith) hv]

theorem eight_and_nine (x y : ℕ → ℝ)
    (h8 : Memory (openChance 8 * (fidelity 8)^2) x)
    (h9 : Memory (openChance 9 * (fidelity 9)^2) y) :
    survive (openChance 8) = 77/81 ∧
    (∀ n, x n ≤ (98/99)^n) ∧ Tendsto x atTop (𝓝 0) ∧ ∀ n, 1/8 ≤ y n := by
  refine ⟨by norm_num [survive,openChance], ?_,
    memory_vanishes h8 (by norm_num [openChance,fidelity]) (by norm_num [openChance,fidelity]), ?_⟩
  · intro n
    have h := below h8 (by norm_num [openChance,fidelity]) n
    norm_num [openChance,fidelity] at h
    exact h
  · intro n
    have h := (above h9 (by norm_num [openChance,fidelity]) (by norm_num [openChance,fidelity]) n).2
    norm_num [openChance,fidelity] at h
    exact h

/-- Pair equal-energy ready and product sectors. The map from ready
index to output channel is an equivalence, allowed to depend on the parent. -/
def exchange {α β : Type} (e : α ≃ β) : Sum α β → Sum α β
  | .inl x => .inr (e x)
  | .inr y => .inl (e.symm y)

theorem exchange_reversible {α β : Type} (e : α ≃ β) :
    Function.Involutive (exchange e) := by
  intro x
  cases x <;> simp [exchange]

end
end ClockSeed
#print axioms ClockSeed.first_meeting
#print axioms ClockSeed.meeting_repeats
#print axioms ClockSeed.no_common_meeting
#print axioms ClockSeed.reversible_gate
#print axioms ClockSeed.read_gate
#print axioms ClockSeed.fixed_growth
#print axioms ClockSeed.survival_floor
#print axioms ClockSeed.point_upper
#print axioms ClockSeed.point_lower
#print axioms ClockSeed.population
#print axioms ClockSeed.below
#print axioms ClockSeed.above
#print axioms ClockSeed.critical
#print axioms ClockSeed.memory_vanishes
#print axioms ClockSeed.survives_but_forgets
#print axioms ClockSeed.phase_survives
#print axioms ClockSeed.copies_bound
#print axioms ClockSeed.seed_copy_ceiling
#print axioms ClockSeed.five_rotors
#print axioms ClockSeed.many_candidates
#print axioms ClockSeed.persistence_budget
#print axioms ClockSeed.binding_counts
#print axioms ClockSeed.binding_threshold
#print axioms ClockSeed.eight_and_nine
#print axioms ClockSeed.exchange_reversible
