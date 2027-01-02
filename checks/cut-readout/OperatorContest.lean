import Mathlib

noncomputable section
namespace OperatorContest
open Filter Topology

variable {X : Type} [DecidableEq X]

/-- Sites reached by the three probes ending in a. The source is exhausted. -/
def ports (a b : X → X) (x : X) : Finset X :=
  ({a x, a (a x), a (b x)} : Finset X).erase x

def food (a b : X → X) (x : X) : ℕ :=
  (ports a b x ∪ ports b a x).card

theorem cap (a b : X → X) (x : X) : (ports a b x).card ≤ 3 := by
  unfold ports
  apply le_trans (Finset.card_le_card (Finset.erase_subset _ _))
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (by simp)))

theorem split (a b : X → X) (x : X) :
    food a b x + (ports a b x ∩ ports b a x).card =
    (ports a b x).card + (ports b a x).card :=
  Finset.card_union_add_card_inter _ _

theorem full (a b : X → X) (x : X) (h : food a b x = 6) :
    (ports a b x).card = 3 ∧ (ports b a x).card = 3 ∧
    (ports a b x ∩ ports b a x).card = 0 := by
  have := split a b x
  have := cap a b x
  have := cap b a x
  omega

theorem returnLoss (a b : X → X) (x : X) (h : a (b x) = x) :
    (ports a b x).card ≤ 2 := by
  have sub : ports a b x ⊆ {a x, a (a x)} := by
    intro y hy
    simp [ports,h] at hy
    simp
    tauto
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans (by simp))

theorem order (a b : X → X) (x : X) (h : a (b x) = b (a x)) :
    food a b x ≤ 5 := by
  have := split a b x
  have := cap a b x
  have := cap b a x
  by_cases e : a (b x) = x
  · have := returnLoss a b x e
    omega
  · have hp : 0 < (ports a b x ∩ ports b a x).card := by
      apply Finset.card_pos.mpr
      exact ⟨a (b x), by simp [ports, e, ← h]⟩
    omega

theorem clone (a : X → X) (x : X) : food a a x ≤ 2 := by
  simp only [food, Finset.union_idempotent, ports, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
  apply le_trans (Finset.card_le_card (Finset.erase_subset _ _))
  exact (Finset.card_insert_le _ _).trans (by simp)

/-- All permutations are eligible. This labelling only exhibits feasibility. -/
abbrev Site := Fin 3 × Fin 5
def step (i : Fin 5) (x : Site) : Site := (x.1+1, 2*x.2+i)
def back (i : Fin 5) (x : Site) : Site := (x.1-1, 3*(x.2-i))
theorem reversible : ∀ i : Fin 5, ∀ x : Site,
    back i (step i x) = x ∧ step i (back i x) = x := by decide

set_option maxRecDepth 8000 in
theorem witness : ∀ x : Site, food (step 0) (step 1) x = 6 ∧
    food (step 0) (step 0) x = 2 ∧ food (step 1) (step 1) x = 2 := by decide

/-- Local reproduction. Each site pays once, split equally if claimed by both types.
    Two independent draws from this parent group form each daughter. -/
def mixed (f p : ℝ) := f*(p*(1-p)+(1-p)*p)
def share (a b : X → X) (x : X) : ℝ :=
  ((ports a b x).card - ((ports a b x ∩ ports b a x).card : ℝ)/2) / food a b x
def rate (a b : X → X) (x : X) := mixed (food a b x) (share a b x)

theorem penalty (f p : ℝ) : f/2 - mixed f p = 2*f*(p-1/2)^2 := by
  unfold mixed
  ring

theorem ceiling (a b : X → X) (x : X) (h : food a b x ≤ 5) :
    rate a b x ≤ 5/2 := by
  unfold rate
  have h' : (food a b x : ℝ) ≤ 5 := by exact_mod_cast h
  have e := penalty (food a b x) (share a b x)
  linarith [show 0 ≤ 2*(food a b x : ℝ)*(share a b x-1/2)^2 by positivity]

theorem champion (a b : X → X) (x : X) (h : food a b x = 6) :
    rate a b x = 3 := by
  obtain ⟨s,t,u⟩ := full a b x h
  norm_num [rate, mixed, share,h,s,u]

theorem optimum (a b : X → X) (x : X) :
    rate a b x ≤ 3 ∧ (rate a b x = 3 ↔ food a b x = 6) := by
  have := split a b x
  have := cap a b x
  have := cap b a x
  by_cases h : food a b x = 6
  · simp [champion a b x h,h]
  · have := ceiling a b x (by omega)
    exact ⟨by linarith, ⟨fun _ => by linarith, fun e => (h e).elim⟩⟩

/-- Pullback on real-valued signals. -/
def pull (a : X → X) : Module.End ℝ (X → ℝ) where
  toFun f x := f (a x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem algebra (a b : X → X) (x : X) (h : rate a b x = 3) :
    pull a * pull b ≠ pull b * pull a := by
  have hx := (optimum a b x).2.mp h
  intro e
  have k := congrArg (fun T : Module.End ℝ (X → ℝ) => T
    (fun y => if y = a (b x) then 1 else 0) x) e
  change (if b (a x) = a (b x) then (1:ℝ) else 0) =
    (if a (b x) = a (b x) then 1 else 0) at k
  have ne : b (a x) ≠ a (b x) := fun eq => by
    have := order a b x eq.symm
    omega
  simp [ne] at k

omit [DecidableEq X] in
theorem noClifford (a b : X → X) (x : X) :
    pull a * pull b ≠ -(pull b * pull a) := by
  intro e
  have k := congrArg (fun T : Module.End ℝ (X → ℝ) => T (fun _ => 1) x) e
  change (1:ℝ) = -1 at k
  norm_num at k

/-- Uniformly sampled starting site. Offspring remain in their founding lineage. -/
def growth [Fintype X] (a b : X → X) :=
  (∑ x, rate a b x) / Fintype.card X

theorem globalCap [Fintype X] [Nonempty X] (a b : X → X) (c : ℝ)
    (h : ∀ x, rate a b x ≤ c) : growth a b ≤ c := by
  unfold growth
  apply (div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card X)).mpr
  simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)

theorem globalWin [Fintype X] [Nonempty X] (a b : X → X)
    (h : ∀ x, food a b x = 6) : growth a b = 3 := by
  have k (x : X) := champion a b x (h x)
  unfold growth
  simp_rw [k]
  simp

theorem defeats [Fintype X] [Nonempty X] (a b : X → X)
    (h : Function.Commute a b) : growth a b ≤ 5/2 :=
  globalCap a b _ (fun x => ceiling a b x (order a b x (h x)))

theorem selected : growth (step 0) (step 1) = 3 :=
  globalWin _ _ (fun x => (witness x).1)

/-- Mixed parents produce three mixed and three clone daughters. Clone parents
    produce two clone daughters. Counts are deterministic population masses. -/
def brood (z : ℝ × ℝ) : ℝ × ℝ := (3*z.1, 3*z.1 + 2*z.2)

theorem counts (m c : ℝ) (n : ℕ) :
    (brood^[n] (m,c)).1 = 3^n*m ∧
    (brood^[n] (m,c)).2 = 3*(3:ℝ)^n*m + 2^n*(c-3*m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [brood,ih.1,ih.2,pow_succ]
    constructor <;> ring

theorem coexist (m c : ℝ) (hm : 0 < m) :
    Tendsto (fun n : ℕ => (brood^[n] (m,c)).1 /
      ((brood^[n] (m,c)).1 + (brood^[n] (m,c)).2)) atTop (𝓝 (1/4)) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num : (2:ℝ)/3 < 1)
  have g := (tendsto_const_nhds (x := m)).div
    ((h.mul_const (c-3*m)).const_add (4*m)) (by simp; positivity)
  convert g using 1
  · ext n
    rw [(counts m c n).1,(counts m c n).2]
    simp only [div_pow, Pi.div_apply]
    rw [← mul_div_mul_left m _ (by positivity : (3:ℝ)^n ≠ 0)]
    congr 1
    field_simp
    ring
  · simp
    field_simp

/-- An upper envelope for the total mass of any commuting lineage, clones
    included, relative to the champion's mixed subpopulation. -/
def weight (z : ℝ × ℝ) := 10*z.1 + z.2
theorem dominated (z w : ℝ × ℝ) (_hm : 0 ≤ z.1) (hc : 0 ≤ z.2)
    (mixedBound : w.1 ≤ 5/2*z.1)
    (births : w.1+w.2 ≤ 5*z.1 + 2*z.2) :
    weight w ≤ 11/4 * weight z := by
  unfold weight
  linarith

theorem vanishes (z : ℕ → ℝ × ℝ) (m : ℝ) (hm : 0 < m)
    (pos : ∀ n, 0 ≤ (z n).1 ∧ 0 ≤ (z n).2)
    (mix : ∀ n, (z (n+1)).1 ≤ 5/2*(z n).1)
    (total : ∀ n, (z (n+1)).1+(z (n+1)).2 ≤ 5*(z n).1 + 2*(z n).2) :
    Tendsto (fun n => ((z n).1+(z n).2)/(3^n*m)) atTop (𝓝 0) := by
  have ub (n : ℕ) : weight (z n) ≤ (11/4)^n * weight (z 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact (dominated _ _ (pos n).1 (pos n).2 (mix n) (total n)).trans
        (mul_le_mul_of_nonneg_left ih (by norm_num))
  apply squeeze_zero (fun n => div_nonneg (add_nonneg (pos n).1 (pos n).2) (by positivity))
    (g := fun n => ((11/4 : ℝ)/3)^n * (weight (z 0)/m))
  · intro n
    rw [div_pow,div_mul_div_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply le_trans _ (ub n)
    unfold weight
    linarith [(pos n).1]
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ (11/4)/3) (by norm_num : (11/4:ℝ)/3 < 1)).mul_const (weight (z 0)/m)

/-- At one move both commuting translations and the two noncommuting
    winners collect the maximum of two. -/
def leftStep (x : Site) : Site := (x.1+1,x.2)
def rightStep (x : Site) : Site := (x.1,x.2+1)
def shortFood (a b : X → X) (x : X) := (({a x,b x} : Finset X).erase x).card
theorem shallow : ∀ x : Site,
    leftStep (rightStep x) = rightStep (leftStep x) ∧
    shortFood leftStep rightStep x = 2 ∧ shortFood (step 0) (step 1) x = 2 := by decide

theorem offspring (a b : X → X) (x : X) (h : food a b x = 6) :
    share a b x = 1/2 ∧ rate a b x = 3 ∧ (food a b x : ℝ) - rate a b x = 3 := by
  obtain ⟨s,_,u⟩ := full a b x h
  rw [champion a b x h]
  norm_num [share,s,u,h]

theorem perSite (a b : X → X) (x : X) (h : Function.Commute a b)
    (m ca cb : ℝ) (hm : 0 ≤ m) (ha : 0 ≤ ca) (hb : 0 ≤ cb) :
    rate a b x*m ≤ 5/2*m ∧
    (food a b x : ℝ)*m + (food a a x : ℝ)*ca + (food b b x : ℝ)*cb ≤
      5*m+2*(ca+cb) := by
  have e := order a b x (h x)
  refine ⟨mul_le_mul_of_nonneg_right (ceiling a b x e) hm, ?_⟩
  have ea : (food a a x : ℝ) ≤ 2 := by exact_mod_cast clone a x
  have eb : (food b b x : ℝ) ≤ 2 := by exact_mod_cast clone b x
  have ec : (food a b x : ℝ) ≤ 5 := by exact_mod_cast e
  linarith [mul_le_mul_of_nonneg_right ea ha, mul_le_mul_of_nonneg_right eb hb,
    mul_le_mul_of_nonneg_right ec hm]

end OperatorContest
