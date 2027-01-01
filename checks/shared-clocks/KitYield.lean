import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Paid recruitment. Python enumerates the concrete finite rows.
The moment arguments below apply to any table satisfying the stated
inequalities. Each pack is a list of paid offers, including siblings. -/
namespace KitYield

-- Work in quarter-units. The initial relative phase is uniform on
-- the three residues. Reversing one step permutes equally likely inputs.
def out (d : Fin 3) : ℕ := if d = 0 then 4 else 1

theorem pair_reflection (d : Fin 3) :
    (out d, out (d + 1)) = (out (-d), out (-d - 1)) := by
  revert d
  decide

theorem third_read (d : Fin 3) :
    (out d = 4 ∧ out (d + 1) = 1 ∧ out (d + 1 - 1) = 4 ↔ d = 0) ∧
    ¬ (out d = 4 ∧ out (d + 1) = 1 ∧ out (d + 1 + 1) = 4) := by
  revert d
  decide

theorem same_energy_more_purchases :
    30 + 30 + 12 = (24 + 24 + 24 : ℕ) ∧
    (30*9/44 + 30*9/44 + 12*9/44 : ℕ) = 14 ∧
    (24*9/44 + 24*9/44 + 24*9/44 : ℕ) = 12 := by decide

abbrev Kind := Fin 8

-- These are precisely the averaging properties used below. The concrete
-- instance is a uniform average of 288 equally likely rows for each i.
structure Table where
  draw : Kind → Fin 288 → List Kind
  avg : (Fin 288 → ℝ) → ℝ
  mono : ∀ {f g}, (∀ k, f k ≤ g k) → avg f ≤ avg g
  constant : ∀ a, avg (fun _ => a) = a
  scale : ∀ a f, avg (fun k => a * f k) = a * avg f

noncomputable def uniform (draw : Kind → Fin 288 → List Kind) : Table where
  draw := draw
  avg f := (∑ k, f k) / 288
  mono := fun h => div_le_div_of_nonneg_right (Finset.sum_le_sum (fun k _ => h k)) (by norm_num)
  constant := by
    intro a
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  scale := by
    intro a f
    rw [← Finset.mul_sum, mul_div_assoc]

abbrev Vec := Kind → ℝ

def mass (w : Vec) : List Kind → ℝ
  | [] => 0
  | i :: is => w i + mass w is

def hit (p : Vec) : List Kind → ℝ
  | [] => 0
  | i :: is => p i + (1 - p i) * hit p is

def reach (B : Table) : ℕ → Vec
  | 0 => fun _ => 1
  | n+1 => fun i => B.avg (fun k => hit (reach B n) (B.draw i k))

def expect (B : Table) (w : Vec) (i : Kind) : ℝ :=
  B.avg (fun k => mass w (B.draw i k))

theorem valid_hit (p : Vec) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (xs : List Kind) :
    hit p xs ∈ Set.Icc (0:ℝ) 1 := by
  induction xs with
  | nil => simp [hit]
  | cons i is ih =>
    rw [hit]
    have h := sub_nonneg.mpr (hp i).2
    exact ⟨add_nonneg (hp i).1 (mul_nonneg h ih.1), by
      linarith [mul_le_mul_of_nonneg_left ih.2 h]⟩

theorem valid_reach (B : Table) (n : ℕ) (i : Kind) :
    reach B n i ∈ Set.Icc (0:ℝ) 1 := by
  induction n generalizing i with
  | zero => simp [reach]
  | succ n ih =>
    have h (k) := valid_hit _ ih (B.draw i k)
    rw [reach]
    constructor
    · simpa only [B.constant] using B.mono (fun k => (h k).1)
    · simpa only [B.constant] using B.mono (fun k => (h k).2)

theorem hit_lower (p w : Vec) (hw : ∀ i, 0 ≤ w i)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (base : ∀ i, w i / 100000000 ≤ p i) (xs : List Kind)
    (cap : mass w xs ≤ 10000) : mass w xs / 100010000 ≤ hit p xs := by
  induction xs with
  | nil => simp [mass,hit]
  | cons i is ih =>
    rw [mass] at cap ⊢
    have tail : mass w is ≤ 10000 := by linarith [hw i]
    have keep := sub_nonneg.mpr (hp i).2
    rw [hit]
    calc
      _ ≤ w i / 100000000 + (1 - w i / 100000000) * (mass w is / 100010000) := by
        linarith [mul_le_mul_of_nonneg_left tail (hw i)]
      _ ≤ p i + (1 - p i) * (mass w is / 100010000) := by
        linarith [mul_nonneg (sub_nonneg.mpr (base i))
          (show 0 ≤ 1 - mass w is / 100010000 by linarith)]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih tail) keep)

theorem all_depths (B : Table) (w : Vec) (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 100000000)
    (cap : ∀ i k, mass w (B.draw i k) ≤ 10000)
    (grow : ∀ i, 10001/10000 * w i ≤ expect B w i) (n : ℕ) (i : Kind) :
    w i / 100000000 ≤ reach B n i := by
  induction n generalizing i with
  | zero =>
    rw [reach]
    linarith [(hw i).2]
  | succ n ih =>
    have hs := B.mono (fun k =>
      hit_lower _ _ (fun j => (hw j).1) (valid_reach B n) ih (B.draw i k) (cap i k))
    simp only [div_eq_inv_mul, B.scale] at hs
    have g := grow i
    unfold expect at g
    rw [reach]
    linarith only [hs,g]

theorem hit_upper (p w : Vec) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (base : ∀ i, p i ≤ w i) (xs : List Kind) : hit p xs ≤ mass w xs := by
  induction xs with
  | nil => simp [hit,mass]
  | cons i is ih =>
    rw [hit, mass]
    linarith [base i, mul_nonneg (hp i).1 (valid_hit p hp is).1]

theorem mass_scale (w : Vec) (a : ℝ) (xs : List Kind) :
    mass (fun i => a * w i) xs = a * mass w xs := by
  induction xs with
  | nil => simp [mass]
  | cons i is ih => simp only [mass,ih,mul_add]

theorem decays (B : Table) (w : Vec) (hw : ∀ i, 1 ≤ w i)
    (drop : ∀ i, expect B w i ≤ 9999/10000 * w i) (n : ℕ) (i : Kind) :
    reach B n i ≤ (9999/10000)^n * w i := by
  induction n generalizing i with
  | zero => simpa [reach] using hw i
  | succ n ih =>
    have hs := B.mono (fun k =>
      hit_upper (reach B n) (fun j => (9999/10000)^n * w j)
        (valid_reach B n) ih (B.draw i k))
    simp only [mass_scale, B.scale] at hs
    have hd := mul_le_mul_of_nonneg_left (drop i)
      (show (0:ℝ) ≤ (9999/10000)^n by positivity)
    unfold expect at hd
    rw [reach,pow_succ]
    linarith only [hs,hd]

theorem extinction (B : Table) (w : Vec) (hw : ∀ i, 1 ≤ w i)
    (drop : ∀ i, expect B w i ≤ 9999/10000 * w i) (i : Kind) :
    Filter.Tendsto (fun n => reach B n i) Filter.atTop (nhds 0) := by
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 9999/10000 by norm_num) (by norm_num)).mul_const (w i)
  rw [zero_mul] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun n => (valid_reach B n i).1) (fun n => decays B w hw drop n i)

-- Local inheritance. The integer checker derives this polynomial from
-- the mean offspring table. This sign convention makes it increasing.
noncomputable def pricePoly (x : ℝ) : ℝ :=
  697139938560*x + 134730263144*x^2 + 547334437*x^3 + 859901*x^4 - 445869785088

theorem bracket :
    pricePoly (57542803768/10^11) < 0 ∧ 0 < pricePoly (57542803770/10^11) := by
  norm_num [pricePoly]

theorem increasing {a b : ℝ} (ha : 0 ≤ a) (lt : a < b) :
    pricePoly a < pricePoly b := by
  unfold pricePoly
  have h2 : a^2 ≤ b^2 := pow_le_pow_left₀ ha lt.le _
  have h3 : a^3 ≤ b^3 := pow_le_pow_left₀ ha lt.le _
  have h4 : a^4 ≤ b^4 := pow_le_pow_left₀ ha lt.le _
  linarith

def act (M : Kind → Kind → ℝ) (x : Vec) : Vec := fun i => ∑ j, M i j * x j

-- Every row can reach the same strict coordinate in one step.
theorem strict_after_one (M : Kind → Kind → ℝ) (x y : Vec)
    (nonneg : ∀ i j, 0 ≤ M i j) (weak : ∀ i, x i ≤ y i)
    (t : Kind) (strict : x t < y t) (access : ∀ i, 0 < M i t)
    (i : Kind) : act M x i < act M y i := by
  apply Finset.sum_lt_sum
  · exact fun j _ => mul_le_mul_of_nonneg_left (weak j) (nonneg i j)
  · exact ⟨t,Finset.mem_univ t,mul_lt_mul_of_pos_left strict (access i)⟩

-- At criticality a nonzero survival vector would be strictly smaller
-- than its mean image, since at least two children can succeed together.
theorem critical_impossible (M : Kind → Kind → ℝ) (p w : Vec)
    (nonneg : ∀ i j, 0 ≤ M i j) (hw : ∀ i, 0 < w i)
    (critical : ∀ i, act M w i = w i) (strict : ∀ i, p i < act M p i) :
    False := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => p j / w j) Finset.univ_nonempty
  have le (j) : p j ≤ p i / w i * w j :=
    (div_le_iff₀ (hw j)).mp (hi j (Finset.mem_univ _))
  have bad : act M p i ≤ p i := by
    calc
      _ ≤ ∑ j, M i j * (p i / w i * w j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le j) (nonneg i j)
      _ = p i / w i * act M w i := by
        unfold act
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
      _ = p i := by rw [critical,div_mul_cancel₀ _ (hw i).ne']
  exact (not_lt_of_ge bad) (strict i)

end KitYield
