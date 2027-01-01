import KitFreight
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Local competition for a vacancy on a cycle. See KIT_NEIGHBOURS.md.
The proof of the drift and its bounds works for any permutation of a finite set.
The two-type inputs are the mean marginal work received on each port. -/
namespace KitNeighbours
open KitFreight
open scoped BigOperators

variable {I : Type} [Fintype I] (s : Equiv.Perm I) (z : I → ℝ)

noncomputable def gap (i : I) := z i - z (s (s i))
noncomputable def contests := ∑ i, (gap s z i)^2
noncomputable def overlap := ∑ i, gap s z i * gap s z (s i)

-- Site s i receives from i and s² i. A vacancy occurs at s² i.
noncomputable def pay (v a l r : ℝ) (i : I) :=
  v + a*z (s i) + l*z i + r*z (s (s i))

theorem fair_tie (p q : ℝ) :
    p*(1-q) + (p*q+(1-p)*(1-q))/2 = 1/2+(p-q)/2 := by ring

theorem vacancy (M u v left old right : ℝ) :
    (M+u-v)*(left-old)+(M+v-u)*(right-old) =
    M*(left+right-2*old)+(left-right)*(u-v) := by ring

-- The left side is 2 M times population size times expected change in count.
noncomputable def scaled (M v a l r : ℝ) :=
  ∑ i, ((M + pay s z v a l r i - pay s z v a l r (s (s i))) *
        (z (s i) - z (s (s i))) +
        (M + pay s z v a l r (s (s i)) - pay s z v a l r i) *
        (z (s (s (s i))) - z (s (s i))))

theorem drift (M v a l r : ℝ) :
    scaled s z M v a l r = a*contests s z + (l+r)*overlap s z := by
  have h : scaled s z M v a l r =
      ∑ i, (M*z (s i) - 2*M*z (s (s i)) + M*z (s (s (s i))) +
        a*(gap s z (s i))^2 + l*(gap s z i * gap s z (s i)) +
        r*(gap s z (s i) * gap s z (s (s i)))) := by
    apply Finset.sum_congr rfl
    intro i _
    unfold gap pay
    ring
  rw [h]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 := Equiv.sum_comp s z
  have h2 := Equiv.sum_comp s (fun i => z (s i))
  have h3 := Equiv.sum_comp s (fun i => z (s (s i)))
  have h4 := Equiv.sum_comp s (fun i => (gap s z i)^2)
  have h5 := Equiv.sum_comp s (fun i => gap s z i * gap s z (s i))
  rw [h3,h2,h1,h4,h5]
  unfold contests overlap
  ring

-- The one-step drift needs just three pair distances and the count.
theorem distances :
    contests s z = 2*((∑ i, (z i)^2) - ∑ i, z i*z (s (s i))) ∧
    overlap s z = (∑ i, z i*z (s i)) - ∑ i, z i*z (s (s (s i))) := by
  constructor
  · have h : contests s z =
        ∑ i, ((z i)^2 + (z (s (s i)))^2 - 2*(z i*z (s (s i)))) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold gap
      ring
    rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Equiv.sum_comp s (fun i => (z (s i))^2), Equiv.sum_comp s (fun i => (z i)^2)]
    ring
  · have h : overlap s z =
        ∑ i, (z i*z (s i) - z i*z (s (s (s i))) -
          z (s i)*z (s (s i)) + z (s (s i))*z (s (s (s i)))) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold gap
      ring
    simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [Equiv.sum_comp s (fun i => z (s i)*z (s (s i)))]
    ring

theorem binary_window (x y u v : ℝ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) :
    -(x-y)^2 ≤ (x-y)*(u-v) ∧ (x-y)*(u-v) ≤ (x-y)^2 := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> norm_num

theorem half (bits : ∀ i, z i = 0 ∨ z i = 1) :
    -contests s z ≤ 2 * overlap s z ∧ 2 * overlap s z ≤ contests s z := by
  have id : 2 * overlap s z =
      ∑ i, gap s z (s i) * (z i - z (s (s (s (s i))))) := by
    have h := Equiv.sum_comp s (fun i => gap s z i * gap s z (s i))
    unfold overlap
    rw [two_mul]
    conv_lhs => rhs; rw [← h]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold gap
    ring
  have h := Equiv.sum_comp s (fun i => (gap s z i)^2)
  rw [id,contests,← h,← Finset.sum_neg_distrib]
  exact ⟨Finset.sum_le_sum fun i _ =>
    (binary_window _ _ _ _ (bits (s i)) (bits (s (s (s i)))) (bits i)
      (bits (s (s (s (s i)))))).1,
    Finset.sum_le_sum fun i _ =>
    (binary_window _ _ _ _ (bits (s i)) (bits (s (s (s i)))) (bits i)
      (bits (s (s (s (s i)))))).2⟩

theorem effective (M v a l r : ℝ) (bits : ∀ i, z i = 0 ∨ z i = 1)
    (hc : 0 < contests s z) :
    let t := overlap s z / contests s z;
    -(1:ℝ)/2 ≤ t ∧ t ≤ 1/2 ∧
      (0 < scaled s z M v a l r ↔ 0 < a + (l+r)*t) := by
  dsimp only
  obtain ⟨lo,hi⟩ := half s z bits
  refine ⟨(le_div_iff₀ hc).mpr (by linarith), (div_le_iff₀ hc).mpr (by linarith), ?_⟩
  rw [drift]
  have e : (a+(l+r)*(overlap s z/contests s z))*contests s z =
      a*contests s z+(l+r)*overlap s z := by field_simp
  rw [← e, mul_pos_iff_of_pos_right hc]

-- If the two masks are identical on either side of every vacancy,
-- the neutral part can shuffle the configuration but there is no drift.
theorem no_contrast (M v a l r : ℝ) (h : ∀ i, z i = z (s (s i))) :
    scaled s z M v a l r = 0 := by
  have he : ∀ i, gap s z i = 0 := fun i => sub_eq_zero.mpr (h i)
  rw [drift]
  simp [contests, overlap, he]

-- Gains are sums over the three possible banks in one role. The difference
-- of the two scores is the number of attempts. Twice the first minus the
-- second is three times the number of deliveries.
def benefitOne (r : Bool) (m : ℕ) : ℤ :=
  gain 1 r 0 false (actions r 0 m 30) + gain 1 r 1 false (actions r 1 m 30) +
  gain 1 r 2 false (actions r 2 m 30)

def sums (r : Bool) (m : ℕ) : ℤ × ℤ :=
  (benefitOne r m - arm r m, 2*benefitOne r m - arm r m)

def tableL : List (ℤ × ℤ) :=
  [(0,0),(30,87),(30,90),(60,177),(30,90),(60,90),(60,180),(90,180)]
def tableR : List (ℤ × ℤ) :=
  [(0,0),(30,87),(30,87),(60,174),(30,90),(60,177),(60,90),(90,177)]

set_option maxHeartbeats 1400000 in
theorem tables :
    (∀ m : Fin 8, sums false m.val = tableL[m.val]?.getD (0,0)) ∧
    (∀ m : Fin 8, sums true m.val = tableR[m.val]?.getD (0,0)) := by
  decide +kernel

abbrev Rule := Fin 8 × Fin 8
def champ : Rule := (6,5)
def rival : Rule := (6,4)

def totalAt (p : Rule) :=
  let h := tableL[p.1.val]?.getD (0,0)
  let j := tableR[p.2.val]?.getD (0,0)
  (h.1+j.1, h.2+j.2)

def spent (p : Rule) := 120 - (totalAt p).1
def sent (p : Rule) := 357 - (totalAt p).2

theorem frame (p : Rule) :
    totalAt p = ((sums false p.1.val).1 + (sums true p.2.val).1,
      (sums false p.1.val).2 + (sums true p.2.val).2) := by
  rw [tables.1, tables.2]; rfl

theorem endpoints : totalAt champ = (120,357) ∧ spent rival = 30 ∧ sent rival = 87 ∧
    ∀ p : Rule, p ≠ champ →
      29*spent p ≤ 10*sent p ∧ 2*spent p < sent p := by
  decide +kernel

-- The geometry is held fixed as the other type is varied.
theorem all_rivals (t : ℝ) (h : t ≤ 1/2) :
    (∀ p : Rule, p ≠ champ → (spent p : ℝ) < sent p * t) ↔ 10/29 < t := by
  constructor
  · intro hs
    have w := hs rival (by decide)
    rw [endpoints.2.1, endpoints.2.2.1] at w
    norm_num at w
    linarith
  · intro ht p hp
    obtain ⟨a,b⟩ := endpoints.2.2.2 p hp
    have e : 29*(spent p : ℝ) ≤ 10*sent p := by exact_mod_cast a
    have f : 2*(spent p : ℝ) < sent p := by exact_mod_cast b
    nlinarith only [mul_pos (sub_pos.mpr ht) (sub_pos.mpr f),
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr e)]

-- Two 11-site words, their entire oriented triple histograms, and the
-- integer numerator of the vacancy drift against the no-send rule.
def slow : List ℕ := [0,0,0,0,1,1,1,0,0,1,1]
def fast : List ℕ := [0,0,0,1,1,0,0,0,1,1,1]
def bit (w : List ℕ) (j : ℕ) : ℕ := w[j%11]?.getD 0

def triple (w : List ℕ) (i : ℕ) := 4*bit w i + 2*bit w (i+1) + bit w (i+2)
def hist (w : List ℕ) :=
  (List.range 8).map fun t => ((List.range 11).map (triple w)).count t

def diff (w : List ℕ) (i : ℕ) : ℤ := (bit w i : ℤ) - bit w (i+2)
def stats (w : List ℕ) : ℤ × ℤ :=
  (((List.range 11).map fun i => (diff w i)^2).sum,
   ((List.range 11).map fun i => diff w i * diff w (i+1)).sum)

def direct (w : List ℕ) : ℤ :=
  let W := fun i => -40*(bit w (i+1) : ℤ) + 60*bit w i + 59*bit w (i+2)
  ((List.range 11).map fun i => diff w (i+1) * (W i - W (i+2))).sum

theorem witness : hist slow = hist fast ∧ hist slow = [2,2,0,2,2,0,2,1] ∧
    stats slow = (8,2) ∧ stats fast = (8,3) ∧
    direct slow = -82 ∧ direct fast = 37 := by decide +kernel

theorem against_hoarder (c d : ℝ) (hc : 0 < c) :
    0 < -40*c + (60+59)*d ↔ 40/119 < d/c := by
  rw [lt_div_iff₀ hc]
  constructor <;> intro <;> linarith

-- With both copiers active the launch rate is 5/9. Each table entry
-- sums over three banks. M=240, so (5/9)/(3*M)=1/1296.
theorem scale_work (u v : ℝ) :
    (5/9)*(u/3-v/3)/240 = (u-v)/1296 := by ring

theorem class_test (M v : ℝ) (bits : ∀ i, z i = 0 ∨ z i = 1)
    (hc : 0 < contests s z) :
    (∀ p : Rule, p ≠ champ → ∀ l r : ℝ, l+r = sent p →
      0 < scaled s z M v (-(spent p : ℝ)) l r) ↔
        10/29 < overlap s z / contests s z := by
  have bound := (effective s z M v 0 0 0 bits hc).2.1
  rw [← all_rivals _ bound]
  constructor
  · intro h p hp
    have e := h p hp (sent p) 0 (add_zero _)
    have j := (effective s z M v (-(spent p : ℝ)) (sent p) 0 bits hc).2.2.mp e
    rw [add_zero] at j
    linarith
  · intro h p hp l r eq
    apply (effective s z M v (-(spent p : ℝ)) l r bits hc).2.2.mpr
    rw [eq]
    linarith [h p hp]

-- Fixation certificate. For n=m+4 the denominator of the hitting
-- probability is (A U^m + B V^m)/(P U^m). See the boundary count in
-- the note. All the finite inequalities below are exact integers.
def X : ℤ := 1296
def C (p : Rule) := X - spent p
def D (p : Rule) := X + spent p
def J (p : Rule) := sent p - 2*spent p
def U (p : Rule) := 2*X + J p
def V (p : Rule) := 2*X - J p
def P (p : Rule) := J p*(C p)^2
def A (p : Rule) := J p*C p*(C p+X)+X*D p*C p
def B (p : Rule) := J p*D p*(X+D p)-X*D p*C p

def advantage (p : Rule) (m : ℕ) : ℤ :=
  ((m:ℤ)+4)*P p*U p^m - (A p*U p^m + B p*V p^m)

def pass (p : Rule) : Prop :=
  0 < C p ∧ 0 < D p ∧ 0 < V p ∧ V p < U p ∧ 0 < P p ∧
  0 < advantage p 5 ∧ U p * advantage p 5 < advantage p 6

instance (p : Rule) : Decidable (pass p) := by unfold pass; infer_instance

set_option maxHeartbeats 1200000 in
theorem base_cases : (∀ p : Rule, p ≠ champ → pass p) ∧
    advantage (0,0) 3 < 0 ∧ advantage (0,0) 4 < 0 := by
  decide +kernel

theorem increments (p : Rule) (m : ℕ) :
    advantage p (m+2) - U p * advantage p (m+1) =
    V p * (advantage p (m+1) - U p * advantage p m) +
    P p * (U p - V p) * U p^(m+1) := by
  unfold advantage
  simp only [pow_succ, Nat.cast_succ]
  ring

theorem all_larger (p : Rule) (hp : p ≠ champ) (m : ℕ) (hm : 5 ≤ m) :
    0 < advantage p m ∧ U p * advantage p m < advantage p (m+1) := by
  obtain ⟨_,_,hv,hvu,hd,h5,h6⟩ := base_cases.1 p hp
  have hu := lt_trans hv hvu
  induction m, hm using Nat.le_induction with
  | base => exact ⟨h5,h6⟩
  | succ m _ ih =>
    constructor
    · exact lt_trans (mul_pos hu ih.1) ih.2
    · apply sub_pos.mp
      rw [increments]
      exact add_pos (mul_pos hv (sub_pos.mpr ih.2))
        (mul_pos (mul_pos hd (sub_pos.mpr hvu)) (pow_pos hu _))

-- A list of (up,down) weights. Common factors may vary by state.
abbrev Weights := List (ℤ × ℤ)

def result : Weights → ℤ × ℤ
  | [] => (1,1)
  | (u,d)::rest =>
    let w := result rest
    (u*w.1, u*w.1 + d*w.2)

def harmonic : Weights → ℝ → ℝ → Prop
  | [], _, y => y = 1
  | (u,d)::rest, x, y =>
    ∃ z, (u:ℝ)*(z-y) = (d:ℝ)*(y-x) ∧ harmonic rest y z

theorem telescope (w : Weights) (x y : ℝ) (h : harmonic w x y) :
    (1-x)*(result w).1 = (y-x)*(result w).2 := by
  induction w generalizing x y with
  | nil => change y = 1 at h; rw [h]; rfl
  | cons e tail ih =>
    rcases e with ⟨u,d⟩
    obtain ⟨z,hz,sub⟩ := h
    simp only [result]
    push_cast
    linear_combination (u:ℝ) * ih y z sub + ((result tail).2:ℝ) * hz

-- k = n-5 wide interior states. The four outer ratios handle the
-- one-site and two-site exceptions at either end.
def middle (p : Rule) (k : ℕ) : Weights :=
  List.replicate k (U p,V p) ++ [(2*C p,V p),(X,D p)]
def rates (p : Rule) (k : ℕ) : Weights :=
  (C p,X)::(U p,2*D p)::middle p k

theorem middle_formula (p : Rule) (k : ℕ) :
    (result (middle p k)).1 = 2*C p*X*U p^k ∧
    J p*(result (middle p k)).2 =
      C p*X*(U p^(k+1)-V p^(k+1)) + J p*(X+D p)*V p^(k+1) := by
  have h : U p - V p = 2*J p := by unfold U V; ring
  induction k with
  | zero =>
    simp only [middle, List.replicate_zero, List.nil_append, result, pow_zero, Nat.zero_add, pow_one]
    constructor
    · ring
    · rw [h]; ring
  | succ k ih =>
    have e : middle p (k+1) = (U p,V p)::middle p k := by
      rw [middle,List.replicate_succ,List.cons_append]; rfl
    rw [e, result]
    dsimp only
    rw [ih.1]
    constructor
    · ring
    · rw [pow_succ _ (k+1), pow_succ _ (k+1)]
      linear_combination V p * ih.2 - C p * X * U p^(k+1) * h

theorem closed (p : Rule) (k : ℕ) :
    J p * (((k:ℤ)+5)*(result (rates p k)).1 - (result (rates p k)).2) =
      2*X*advantage p (k+1) := by
  simp only [rates,result,advantage,A,B,P,Nat.cast_succ,pow_succ]
  rw [(middle_formula p k).1]
  have h := (middle_formula p k).2
  rw [pow_succ, pow_succ] at h
  linear_combination -2 * X * D p * h

theorem positive_weights (w : Weights)
    (good : ∀ e ∈ w, 0 < e.1 ∧ 0 < e.2) :
    0 < (result w).1 ∧ 0 < (result w).2 := by
  induction w with
  | nil => decide
  | cons e tail ih =>
    rcases e with ⟨u,d⟩
    obtain ⟨hu,hd⟩ := good _ (List.mem_cons_self ..)
    obtain ⟨hp,hq⟩ := ih (fun j hj => good j (List.mem_cons_of_mem _ hj))
    rw [result]
    exact ⟨mul_pos hu hp, add_pos (mul_pos hu hp) (mul_pos hd hq)⟩

-- Conditional only on the stated boundary weights and harmonic hitting
-- probabilities. The construction of that chain is checked separately.
theorem above_neutral (p : Rule) (hp : p ≠ champ) (k : ℕ) (hk : 4 ≤ k)
    (w : ℝ) (h : harmonic (rates p k) 0 w) :
    1 / ((k:ℝ)+5) < w := by
  obtain ⟨hc,hd,hv,hu,_,_,_⟩ := base_cases.1 p hp
  have hx : 0 < X := by decide
  have hj : 0 < J p := by unfold U V at hu; omega
  have stable := (all_larger p hp (k+1) (by omega)).1
  have he := closed p k
  have hb : 0 < J p * (((k:ℤ)+5)*(result (rates p k)).1 - (result (rates p k)).2) := by
    rw [he]; exact mul_pos (by omega) stable
  have hi := sub_pos.mp (pos_of_mul_pos_right hb hj.le)
  have pos := (positive_weights (rates p k) (by
    intro e hmem
    simp only [rates,middle,List.mem_cons,List.mem_append,List.mem_replicate,
      List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl | rfl | ⟨_, rfl⟩ | rfl | rfl <;> dsimp <;> constructor <;> omega)).2
  have hr : (0:ℝ) < ((result (rates p k)).2 : ℝ) := by exact_mod_cast pos
  have hh : ((result (rates p k)).2 : ℝ) < ((k:ℝ)+5)*(result (rates p k)).1 := by
    exact_mod_cast hi
  have rel := telescope _ _ _ h
  simp only [sub_zero,one_mul] at rel
  rw [rel] at hh
  rw [div_lt_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_right _ hr.le
  linarith

end KitNeighbours
