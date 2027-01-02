import Mathlib

noncomputable section
namespace OperatorUpkeep
open Filter Topology

/-- c is reset work per active operator in units of one fresh site's work.
    The ideal symmetric, unbiased bit model is a physical assumption. -/
def cost (bits T kB work : ℝ) := bits * kB * T * Real.log 2 / work

def retain (k : ℕ) : ℝ := k.factorial * (1/(k:ℝ))^k
def ceiling (k : ℕ) (c : ℝ) := max 0 ((k:ℝ)*(k+1-c)) * retain k

def daughters {k : ℕ} (f c : ℝ) (p : Fin k → ℝ) :=
  max 0 (f-k*c) * (k.factorial * ∏ i, p i)

theorem retention {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    (∏ i, p i) ≤ (1/(k:ℝ))^k := by
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ => 1) p
    (by intros; norm_num) (by simp; exact hk) (fun i _ => hp i)
  simp [hs] at h
  have e := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg
    (fun i _ => hp i)) _) h k
  rw [Real.rpow_inv_natCast_pow (Finset.prod_nonneg (fun i _ => hp i)) hk.ne'] at e
  simpa using e

theorem resourceBound {k : ℕ} (hk : 0 < k) (f c : ℝ) (p : Fin k → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hf : f ≤ (k:ℝ)*(k+1)) : daughters f c p ≤ ceiling k c := by
  unfold daughters ceiling retain
  exact mul_le_mul (max_le_max le_rfl (by linarith))
    (mul_le_mul_of_nonneg_left (retention hk p hp hs) (by positivity))
    (mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ => hp i))) (by positivity)

theorem attained (k : ℕ) (c : ℝ) :
    daughters ((k:ℝ)*(k+1)) c (fun _ : Fin k => 1/(k:ℝ)) = ceiling k c := by
  simp [daughters,ceiling,retain,mul_sub]

theorem half (k : ℕ) (hk : 0 < k) :
    ((k:ℝ)/((k:ℝ)+1))^k ≤ 1/2 := by
  have h : 0 < (k:ℝ) := by positivity
  have e := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/(k:ℝ) by linarith [one_div_pos.mpr h]) k
  rw [show (1:ℝ)+(k:ℝ)*(1/k) = 2 by field_simp;ring,
      show (1:ℝ)+1/k = (k+1)/(k:ℝ) by field_simp, div_pow] at e
  rw [div_pow,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [(le_div_iff₀ (by positivity : 0 < (k:ℝ)^k)).mp e]

theorem descent (k : ℕ) (c : ℝ) (hk : 3 ≤ k) (hc : c ≤ (k:ℝ)-1) :
    ceiling (k+1) c ≤ ceiling k c := by
  have hk3 : (3:ℝ) ≤ k := by exact_mod_cast hk
  have h : 0 < (k:ℝ) := by linarith
  have e : 0 < (k:ℝ)+1-c := by linarith
  have g : 0 < (k:ℝ)+1+1-c := by linarith
  unfold ceiling retain
  rw [Nat.factorial_succ]
  push_cast
  rw [max_eq_right (by positivity),max_eq_right (by positivity),pow_succ]
  have q := mul_le_mul_of_nonneg_right (half k (by omega))
    (show 0 ≤ ((k:ℝ)+1)*(k+1+1-c) by positivity)
  have v : ((k:ℝ)+1)*(k+1+1-c)*((k:ℝ)/((k:ℝ)+1))^k ≤ (k:ℝ)*(k+1-c) := by
    nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)-1 by linarith) (sub_nonneg.mpr hc)]
  apply le_trans _ (mul_le_mul_of_nonneg_left v
    (show 0 ≤ (k.factorial:ℝ)*(1/(k:ℝ))^k by positivity) |>.trans_eq (by ring :
      (k.factorial:ℝ)*(1/(k:ℝ))^k*(k*(k+1-c)) =
      (k:ℝ)*(k+1-c)*(k.factorial*(1/(k:ℝ))^k)))
  simp only [div_pow,one_pow]
  field_simp
  exact le_rfl

theorem tailBound (j k : ℕ) (c : ℝ) (hj : 3 ≤ j) (hc : c ≤ (j:ℝ)-1) (hk : j ≤ k) :
    ceiling k c ≤ ceiling j c := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih => exact (descent k c (by omega) (hc.trans (sub_le_sub_right (by exact_mod_cast h) _))).trans ih

theorem three (k : ℕ) (c : ℝ) (lo : 1 < c) (hi : c < 19/7)
    (hk : 0 < k) (ne : k ≠ 3) : ceiling k c < ceiling 3 c := by
  have aux (j : ℕ) (hj : j = 1 ∨ j = 2 ∨ j = 4) : ceiling j c < ceiling 3 c := by
    rcases hj with rfl|rfl|rfl <;> norm_num [ceiling,retain,Nat.factorial] <;>
      simp only [max_def] <;> split_ifs <;> first | linarith | constructor <;> linarith
  by_cases h : 4 ≤ k
  · exact lt_of_le_of_lt (tailBound 4 k c (by decide) (by norm_num;linarith) h)
      (aux 4 (by decide))
  exact aux k (by omega)

theorem two (k : ℕ) (c : ℝ) (hc : c < 1) (hk : 0 < k) (ne : k ≠ 2) :
    ceiling k c < ceiling 2 c := by
  have aux (j : ℕ) (hj : j = 1 ∨ j = 3) : ceiling j c < ceiling 2 c := by
    rcases hj with rfl|rfl <;> norm_num [ceiling,retain,Nat.factorial] <;>
      simp only [max_def] <;> split_ifs <;> first | linarith | constructor <;> linarith
  by_cases h : 3 ≤ k
  · exact lt_of_le_of_lt (tailBound 3 k c (by decide) (by norm_num;linarith) h)
      (aux 3 (by decide))
  exact aux k (by omega)

abbrev Route (k : ℕ) := Fin k ⊕ (Fin k × Fin k)
variable {k : ℕ} {X : Type}

def run (a : Fin k → X → X) (x : X) : Route k → X
  | .inl i => a i x
  | .inr (i,j) => a j (a i x)

def fresh [DecidableEq X] (a : Fin k → X → X) (x : X) :=
  ((Finset.univ.image (run a x)).erase x).card

theorem routes (k : ℕ) : Fintype.card (Route k) = k*(k+1) := by
  simp [Route]
  ring

theorem cap [DecidableEq X] (a : Fin k → X → X) (x : X) :
    fresh a x ≤ k*(k+1) := by
  unfold fresh
  exact (Finset.card_le_card (Finset.erase_subset _ _)).trans
    (Finset.card_image_le.trans (by rw [Finset.card_univ,routes]))

theorem separate [DecidableEq X] (a : Fin k → X → X) (x : X)
    (h : fresh a x = k*(k+1)) : Function.Injective (run a x) := by
  have e : (Finset.univ.image (run a x)).card = (Finset.univ : Finset (Route k)).card := by
    apply le_antisymm Finset.card_image_le
    rw [Finset.card_univ,routes,← h]
    exact Finset.card_le_card (Finset.erase_subset _ _)
  exact fun _ _ => (Finset.card_image_iff.mp e) (Finset.mem_univ _) (Finset.mem_univ _)

theorem order [DecidableEq X] (a : Fin k → X → X) (x : X)
    (h : fresh a x = k*(k+1)) (i j : Fin k) (ne : i ≠ j) :
    a j (a i x) ≠ a i (a j x) := by
  intro e
  have t := separate a x h (a₁ := Sum.inr (i,j)) (a₂ := Sum.inr (j,i)) e
  exact ne (congrArg Prod.fst (Sum.inr.inj t))

abbrev Site := Fin 3 × Fin 10
def move (i : Fin 3) (x : Site) : Site := (x.1+1, 3*x.2 + (i.castLE (by decide) : Fin 10))
def undo (i : Fin 3) (x : Site) : Site := (x.1-1, 7*(x.2 - (i.castLE (by decide) : Fin 10)))

theorem reversible : ∀ i : Fin 3, ∀ x : Site,
    undo i (move i x) = x ∧ move i (undo i x) = x := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem witness : ∀ x : Site, fresh move x = 12 := by decide

theorem winner (a : Fin k → X → X) [DecidableEq X] (x : X) (y : Site)
    (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (c : ℝ) (lo : 1 < c) (hi : c < 19/7) (hk : 0 < k) (ne : k ≠ 3) :
    daughters (fresh a x) c p <
      daughters (fresh move y) c (fun _ : Fin 3 => 1/3) := by
  refine lt_of_le_of_lt (resourceBound hk _ c p hp hs (by exact_mod_cast cap a x)) ?_
  rw [witness y]
  convert three k c lo hi hk ne using 1
  convert attained 3 c using 2
  norm_num

theorem mustSeparate [DecidableEq X] (a : Fin 3 → X → X) (x : X)
    (p : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (c : ℝ) (hi : c < 19/7)
    (best : daughters (fresh a x) c p = ceiling 3 c) :
    ∀ i j : Fin 3, i ≠ j → a j (a i x) ≠ a i (a j x) := by
  apply order a x
  have e := retention (by decide : 0 < 3) p hp hs
  have z := cap a x
  by_contra h
  have v : (fresh a x : ℝ) ≤ 11 := by exact_mod_cast (show fresh a x ≤ 11 by omega)
  have bnd : daughters (fresh a x) c p ≤ max 0 (11-3*c) * retain 3 := by
    unfold daughters retain
    apply mul_le_mul _ (mul_le_mul_of_nonneg_left e (by positivity))
      (mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ => hp i))) (by positivity)
    apply max_le_max le_rfl
    push_cast
    linarith
  rw [best] at bnd
  apply (not_lt_of_ge bnd)
  unfold ceiling
  apply mul_lt_mul_of_pos_right _ (by norm_num [retain,Nat.factorial])
  push_cast
  refine lt_of_lt_of_le (max_lt ?_ ?_) (le_max_right _ _) <;> linarith

/-- Relabelling or extending sites with any invertible extra dynamics cannot
    improve or spoil a saturated two-step harvest. -/
def lift (b : Fin 3 → Equiv.Perm X) (i : Fin 3) (x : Site × X) :=
  (move i x.1, b i x.2)

theorem projection (b : Fin 3 → Equiv.Perm X) (x : Site × X) (r : Route 3) :
    (run (lift b) x r).1 = run move x.1 r := by
  rcases r with i|⟨i,j⟩ <;> rfl

theorem noReturn : ∀ x : Site, ∀ r : Route 3, run move x r ≠ x := by decide

theorem liftWins [DecidableEq X] (b : Fin 3 → Equiv.Perm X) (x : Site × X) :
    fresh (lift b) x = 12 := by
  have inj : Function.Injective (run (lift b) x) := by
    intro r s h
    apply separate move x.1 (witness x.1)
    rw [← projection b x r, ← projection b x s,h]
  have absent : x ∉ Finset.univ.image (run (lift b) x) := by
    intro h
    obtain ⟨r,_,e⟩ := Finset.mem_image.mp h
    exact noReturn x.1 r (by rw [← projection b x r,e])
  unfold fresh
  rw [Finset.erase_eq_of_notMem absent,Finset.card_image_of_injective _ inj,
    Finset.card_univ,routes]

theorem relative (r s : ℝ) (hr : 0 ≤ r) (h : r < s) :
    Tendsto (fun n : ℕ => r^n/s^n) atTop (𝓝 0) := by
  have hs := hr.trans_lt h
  simpa only [div_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hr hs.le) ((div_lt_one hs).mpr (by simpa))

theorem perProbe (k : ℕ) (q : ℝ) (hq : q < 1) (hk : 0 < k) (ne : k ≠ 2) :
    (1-q)*ceiling k 0 < (1-q)*ceiling 2 0 :=
  mul_lt_mul_of_pos_left (two k 0 (by norm_num) hk ne) (by linarith)

end OperatorUpkeep
