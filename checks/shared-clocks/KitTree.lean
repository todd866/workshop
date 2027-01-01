import KitLoad
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Waiting, winding and recurrent markets. Geometric lifts, contact
accounting and the transition support are described in KIT_TREE.md. -/
namespace KitTree
open scoped Function

-- A directed chain with a copy of its first vertex at the end. Orient the
-- walk so the last lift starts at least as high as the first one.
theorem lifted_stop {N : ℕ} (h : ℕ → ℕ → ℤ) (L : ℤ) (hn : 0 < N)
    (init : ∀ i ≤ N, h 0 i ≤ L) (wind : ∀ t, h t 0 ≤ h t N)
    (unit : ∀ t i, i < N → h (t+1) (i+1) ≤ h t (i+1) + 1)
    (waits : ∀ t i, i < N → h t (i+1) = L →
      h t (i+1) < h (t+1) (i+1) → L < h t i) :
    ∀ t i, i ≤ N → h t i ≤ L := by
  intro t
  induction t with
  | zero => exact init
  | succ t ih =>
    have tail (j : ℕ) (hj : j < N) : h (t+1) (j+1) ≤ L := by
      have hi := ih (j+1) hj
      have hu := unit t j hj
      by_contra! hh
      exact (not_lt_of_ge (ih j hj.le)) (waits t j hj (by omega) (by omega))
    intro i hi
    cases i with
    | zero =>
      have last := tail (N-1) (by omega)
      rw [Nat.sub_add_cancel hn] at last
      exact (wind _).trans last
    | succ j => exact tail j hi

-- x i is the hypothetical charge at a common lifted layer B. It can
-- be computed from that edge's own first funded tie, even before a jam.
theorem winding_barrier {N : ℕ} (q k x : Fin N → ℕ)
    (h : ℕ → ℕ → ℤ) (B : ℤ) (hn : 0 < N)
    (hk : ∀ i, k i < q i) (hx : ∀ i, x i < q i)
    (hc : ∀ i, (q i).Coprime (k i))
    (pp : Set.Pairwise (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)) (Nat.Coprime on q))
    (init : ∀ i ≤ N, h 0 i ≤ B) (wind : ∀ t, h t 0 ≤ h t N)
    (unit : ∀ t i, i < N → h (t+1) (i+1) ≤ h t (i+1) + 1)
    (pays : ∀ t (i : Fin N) (j : ℕ), h t (i.val+1) = B+j →
      h t (i.val+1) < h (t+1) (i.val+1) →
      k i ≤ KitLoad.state (q i) (k i) (x i) j → B+j < h t i.val) :
    ∃ j < ∏ i, q i, ∀ t i, i ≤ N → h t i ≤ B+j := by
  obtain ⟨j, hj, hit⟩ := KitLoad.joint q k x k Finset.univ hk hx hk hc pp
  refine ⟨j, hj, lifted_stop h (B+j) hn ?_ wind unit ?_⟩
  · intro i hi
    have := init i hi
    omega
  · intro t i hi he hm
    exact pays t ⟨i,hi⟩ j he hm (hit ⟨i,hi⟩ (Finset.mem_univ _)).ge

-- A single closed communicating class is used as the type S. Any
-- supported one-step transition stays in this class.
variable {S : Type*} {step : S → S → Prop}

theorem invariant (comm : ∀ a b, Relation.ReflTransGen step a b) (v : S → ℕ)
    (mono : ∀ a b, step a b → v a ≤ v b) : ∀ a b, v a = v b := by
  have le (a b : S) : v a ≤ v b := by
    have p := comm a b
    induction p with
    | refl => exact le_rfl
    | tail _ h ih => exact ih.trans (mono _ _ h)
  exact fun a b => le_antisymm (le a b) (le b a)

theorem protected_counts (comm : ∀ a b, Relation.ReflTransGen step a b)
    (cut safe : S → ℕ) (cycle : S → Prop)
    (retire : ∀ a b, step a b → cut a ≤ cut b)
    (marked : ∀ a, cycle a → ∃ b, step a b ∧ cut a < cut b)
    (keep : ∀ a b, step a b → cut a = cut b → safe a ≤ safe b)
    : (∀ a, ¬ cycle a) ∧ (∀ a b, cut a = cut b) ∧ (∀ a b, safe a = safe b) := by
  have hcut := invariant comm cut retire
  have hsafe := invariant comm safe (fun a b h => keep a b h (hcut a b))
  refine ⟨?_, hcut, hsafe⟩
  intro a h
  obtain ⟨b, _, he⟩ := marked a h
  exact he.ne (hcut a b)

-- At the largest vacancy count in a recurrent class, a price that
-- suppresses every birth also rules out further loss on that path.
theorem no_sales (empty : S → ℕ) (a : S) (hi : ∀ b, empty b ≤ empty a)
    (noSale : S → S → Prop) (mono : ∀ i j, noSale i j → empty i ≤ empty j)
    (b : S) (path : Relation.ReflTransGen noSale a b) : empty b = empty a := by
  apply le_antisymm (hi b)
  induction path with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans (mono _ _ h)

theorem no_boundary_sale (safe : S → ℕ) (same : ∀ a b, safe a = safe b)
    (a : S) : ¬ ∃ b, step a b ∧ safe a < safe b := by
  rintro ⟨b, _, h⟩
  exact h.ne (same a b)

-- In a fixed supported class an edge between a paying and an empty
-- branch would permit a birth. Occupancy therefore propagates by paths.
theorem occupation {V : Type*} (touch : V → V → Prop)
    (conn : ∀ a b, Relation.ReflTransGen touch a b)
    (used : V → Prop) (noBoundary : ∀ a b, touch a b → used a → used b) :
    (∀ a, ¬ used a) ∨ ∀ a, used a := by
  by_cases hh : ∃ a, used a
  · obtain ⟨a, ha⟩ := hh
    right
    intro b
    have p := conn a b
    induction p with
    | refl => exact ha
    | tail _ h ih => exact noBoundary _ _ h ih
  · exact Or.inl (not_exists.mp hh)

-- Use V for the retained slots of the class. On a no-sale continuation
-- a remaining E can be forced to fail. With no E's, an occupied/vacant
-- boundary permits a paid YY copy. Both reachability facts are inputs.
theorem class_choice {V : Type*} [Fintype S] [Nonempty S]
    (safe empty : S → ℕ) (same : ∀ a b, safe a = safe b)
    (used good : S → V → Prop) (touch : V → V → Prop)
    (conn : ∀ i j, Relation.ReflTransGen touch i j)
    (noSale : S → S → Prop) (mono : ∀ i j, noSale i j → empty i ≤ empty j)
    (lose : ∀ a i, used a i → ¬ good a i →
      ∃ b, Relation.ReflTransGen noSale a b ∧ empty a < empty b)
    (sell : ∀ a, (∀ i, used a i → good a i) →
      ∀ i j, touch i j → used a i → ¬ used a j →
      ∃ b c, step b c ∧ safe b < safe c) :
    ∃ a, (∀ i, ¬ used a i) ∨ (∀ i, used a i ∧ good a i) := by
  obtain ⟨a, _, top⟩ := Finset.exists_max_image Finset.univ empty Finset.univ_nonempty
  have funded (i : V) (hi : used a i) : good a i := by
    by_contra hn
    obtain ⟨b, path, h⟩ := lose a i hi hn
    exact h.ne (no_sales empty a (fun c => top c (Finset.mem_univ _)) noSale mono b path).symm
  have next (i j : V) (ht : touch i j) (hi : used a i) : used a j := by
    by_contra hj
    obtain ⟨b, c, _, h⟩ := sell a funded i j ht hi hj
    exact h.ne (same b c)
  refine ⟨a, ?_⟩
  rcases occupation touch conn (used a) next with none | all
  · exact Or.inl none
  · exact Or.inr fun i => ⟨all i, funded i (all i)⟩

-- A gap never wraps when both ends wait. Starting from any finite cut,
-- the difference between the two counts is the change in the lifted gap.
theorem count_band (l r x y : ℤ) (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1)
    (gap : y = x + l - r) : |l-r| ≤ 2 := by
  rw [abs_le]
  omega

-- A packing of disjoint two-hop neighbourhoods supplies many chances.
theorem packing (n D interior candidates balls volume : ℕ)
    (degreeSum : n ≤ 2 + (D-1)*interior)
    (cover : interior ≤ 1+D*candidates) (pack : candidates ≤ volume*balls) :
    n ≤ 2 + (D-1)*(1+D*(volume*balls)) := by
  apply degreeSum.trans
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (cover.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ pack) _))) _

-- Equal-phase, fully stocked donors against identical other ends.
def spare (g : ℕ) := 32 - (12+g)

theorem individual_toll :
    spare 0 = 20 ∧ spare 1 = 19 ∧ spare 2 = 18 ∧
    (Finset.Icc 12 21 ∩ Finset.Iic (spare 0)).card = 9 ∧
    (Finset.Icc 12 21 ∩ Finset.Iic (spare 1)).card = 8 := by decide

theorem transmission_cost {e : ℝ} (he : e < 1/2) :
    (8*(1-e)+9*e)/17 < 1/2 := by linarith

theorem offer_interval (t f : ℕ) (ht : t ≤ 2) (hf : f = 6 ∨ f = 2-t) :
    12 ≤ f+32-(12+t)-6 ∧ f+32-(12+t)-6 < 21 := by omega

-- A fair choice on the two cycle edges touching a seed vertex.
theorem protect_pair (m : ℕ) (hm : 2 ≤ m) :
    ((2:ℝ)/m)*(1/2) = 1/m ∧ (1:ℝ)/m + 1/m ≤ 1 := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0:ℝ) < m := by linarith
  constructor
  · ring
  · rw [← add_div, div_le_iff₀ hpos]
    linarith

theorem many_seeds {p : ℝ} (hp : 0 < p) (hu : p ≤ 1) :
    Filter.Tendsto (fun n : ℕ => 1 - (1-p)^n) Filter.atTop (nhds 1) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : (0:ℝ) ≤ 1-p)
    (by linarith : 1-p < (1:ℝ))
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h

-- Each slot has rank 0 (unprotected), 1 (vacant), 2 (YY) or 3 (retired).
-- Only the constructed path needs to respect this order.
def rank (c y v : ℕ) := 3*c + 2*y + v

theorem paid_progress (c y v m : ℕ) (h : c+y+v ≤ m) :
    rank c y v ≤ 3*m ∧
    rank c y v < rank c y (v+1) ∧
    rank c y (v+1) < rank c (y+1) v ∧
    rank c (y+1) v < rank (c+1) y v ∧
    rank c y v < rank (c+1) y v := by unfold rank; omega

theorem block_bound (u : ℕ → ℝ) (p : ℝ) (h : 0 < p) (hp : p ≤ 1)
    (start : u 0 ≤ 1) (stepBound : ∀ i, u (i+1) ≤ (1-p)*u i) :
    (∀ n, u n ≤ (1-p)^n) ∧ ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, u n < ε := by
  have le (n : ℕ) : u n ≤ (1-p)^n := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ']
      exact (stepBound n).trans (mul_le_mul_of_nonneg_left ih (by linarith))
  refine ⟨le, fun ε he => ?_⟩
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : (0:ℝ) ≤ 1-p)
    (by linarith : 1-p < (1:ℝ))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds he))
  exact ⟨N, fun n hn => (le n).trans_lt (hN n hn)⟩

end KitTree
