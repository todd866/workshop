import KitOutage
import KitInvasion

namespace KitMesh
open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

-- F i consists of the free latches in row i outside every risky
-- rectangle. H i consists of absent contracts. Three free corners
-- can point around any fourth corner, so that corner must be absent.
def Shield (s : Finset α) (F H : α → Finset β) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x ∈ F i, x ∈ F j → (F j).erase x ⊆ H i

omit [DecidableEq α] in
theorem separated (s : Finset α) (t : Finset β) (F : α → Finset β)
    (inside : ∀ i ∈ s, F i ⊆ t)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (F i) (F j)) :
    ∑ i ∈ s, (F i).card ≤ t.card := by
  have hd : (s : Set α).PairwiseDisjoint F :=
    fun i hi j hj ne => sep i hi j hj ne
  rw [← Finset.card_biUnion hd]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.mp hx
  exact inside i hi h

omit [DecidableEq α] in
theorem small_row (s : Finset α) (F H : α → Finset β) (h : Shield s F H)
    (overlap : ¬ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (F i) (F j)) :
    ∃ i ∈ s, (F i).card ≤ (H i).card + 1 := by
  push Not at overlap
  obtain ⟨i,hi,j,hj,ne,bad⟩ := overlap
  obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp bad
  have a := card_le_card (h i hi j hj ne x hx hy)
  have b := card_le_card (h j hj i hi ne.symm x hy hx)
  rw [card_erase_of_mem hy] at a
  rw [card_erase_of_mem hx] at b
  by_cases le : (F i).card ≤ (F j).card
  · exact ⟨i,hi,by omega⟩
  · exact ⟨j,hj,by omega⟩

theorem partial_bound (s : Finset α) (t : Finset β) (F H : α → Finset β)
    (inside : ∀ i ∈ s, F i ⊆ t) (h : Shield s F H) :
    ∑ i ∈ s, (F i).card ≤ t.card + s.card + ∑ i ∈ s, (H i).card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (F i) (F j)
    · have := separated s t F inside sep
      omega
    obtain ⟨i,hi,small⟩ := small_row s F H h sep
    have sub := erase_subset i s
    have rest := ih (s.erase i) (erase_ssubset hi)
      (fun j hj => inside j (sub hj)) (fun j hj k hk => h j (sub hj) k (sub hk))
    rw [card_erase_of_mem hi] at rest
    have f := sum_erase_add _ (fun j => (F j).card) hi
    have g := sum_erase_add _ (fun j => (H j).card) hi
    have := card_pos.mpr ⟨i,hi⟩
    omega

theorem full_bound (s : Finset α) (t : Finset β) (F : α → Finset β)
    (hs : 2 ≤ s.card) (ht : 2 ≤ t.card)
    (inside : ∀ i ∈ s, F i ⊆ t) (h : Shield s F (fun _ => ∅)) :
    (∑ i ∈ s, (F i).card) + 2 ≤ t.card + s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (F i) (F j)
    · have := separated s t F inside sep
      omega
    by_cases big : 3 ≤ s.card
    · obtain ⟨i,hi,small⟩ := small_row s F _ h sep
      simp only [card_empty] at small
      have sub := erase_subset i s
      have rest := ih (s.erase i) (erase_ssubset hi) (by rw [card_erase_of_mem hi]; omega)
        (fun j hj => inside j (sub hj)) (fun j hj k hk => h j (sub hj) k (sub hk))
      rw [card_erase_of_mem hi] at rest
      have f := sum_erase_add _ (fun j => (F j).card) hi
      omega
    push Not at sep
    obtain ⟨i,hi,j,hj,ne,bad⟩ := sep
    obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp bad
    have a := card_le_card (h i hi j hj ne x hx hy)
    have b := card_le_card (h j hj i hi ne.symm x hy hx)
    rw [card_erase_of_mem hy, card_empty] at a
    rw [card_erase_of_mem hx, card_empty] at b
    have eq : s = {i,j} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro k hk
        simp only [mem_insert, mem_singleton] at hk
        rcases hk with rfl|rfl <;> assumption
      · rw [Finset.card_pair ne]; omega
    rw [eq, sum_pair ne, Finset.card_pair ne]
    omega

omit [DecidableEq α] in
theorem large_row_separate {s : Finset α} {F : α → Finset β}
    (h : Shield s F (fun _ => ∅)) {i : α} (hi : i ∈ s)
    (big : 2 ≤ (F i).card) {j : α} (hj : j ∈ s) (ne : j ≠ i) :
    Disjoint (F j) (F i) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  have a := card_le_card (h j hj i hi ne x hx hy)
  rw [card_erase_of_mem hy, card_empty] at a
  omega

-- Equality localizes all free contacts to two stars, with no free
-- contract between their centres. The remaining block is rectangular.
theorem two_stars (s : Finset α) (t : Finset β) (F : α → Finset β)
    (hs : 3 ≤ s.card) (ht : 3 ≤ t.card)
    (inside : ∀ i ∈ s, F i ⊆ t) (h : Shield s F (fun _ => ∅))
    (eq : (∑ i ∈ s, (F i).card) + 2 = t.card + s.card) :
    ∃ i ∈ s, ∃ x ∈ t, F i = t.erase x ∧ ∀ j ∈ s.erase i, F j = {x} := by
  have large : ∃ i ∈ s, 2 ≤ (F i).card := by
    by_contra! bad
    have a := Finset.sum_le_sum (s := s) (f := fun j => (F j).card) (g := fun _ => 1)
      (fun j hj => Nat.le_of_lt_succ (bad j hj))
    simp only [sum_const, smul_eq_mul, mul_one] at a
    omega
  obtain ⟨i,hi,big⟩ := large
  have rem : ∀ j ∈ s.erase i, F j ⊆ t \ F i := by
    intro j hj y hy
    obtain ⟨ne,hj'⟩ := mem_erase.mp hj
    exact mem_sdiff.mpr ⟨inside j hj' hy, Finset.disjoint_left.mp
      (large_row_separate h hi big hj' ne) hy⟩
  have f := sum_erase_add _ (fun j => (F j).card) hi
  have a := card_sdiff_of_subset (inside i hi)
  have b := card_erase_of_mem hi
  have c := card_le_card (inside i hi)
  have one : (t \ F i).card = 1 := by
    by_cases many : 2 ≤ (t \ F i).card
    · have sub := erase_subset i s
      have e := full_bound (s.erase i) (t \ F i) F (by omega) many rem
        (fun j hj k hk => h j (sub hj) k (sub hk))
      omega
    have d := Finset.sum_le_sum (s := s.erase i) (f := fun j => (F j).card)
      (g := fun _ => (t \ F i).card) (fun j hj => card_le_card (rem j hj))
    by_contra hn
    rw [show (t \ F i).card = 0 by omega] at d
    simp only [Finset.sum_const_zero] at d
    omega
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  have xt := mem_sdiff.mp (show x ∈ t \ F i by rw [hx]; simp)
  refine ⟨i,hi,x,xt.1,?_,?_⟩
  · ext y
    rw [mem_erase]
    have same : y ∈ t ∧ y ∉ F i ↔ y = x := by rw [← mem_sdiff, hx, mem_singleton]
    constructor
    · intro hy
      exact ⟨fun e => xt.2 (e ▸ hy),inside i hi hy⟩
    · intro hy
      by_contra hny
      exact hy.1 (same.mp ⟨hy.2,hny⟩)
  · intro j hj
    have bound : ∀ k ∈ s.erase i, (F k).card ≤ 1 :=
      fun k hk => (card_le_card (rem k hk)).trans one.le
    have v : (F j).card = 1 := by
      by_contra hn
      have d := Finset.sum_lt_sum (s := s.erase i) (f := fun k => (F k).card)
        (g := fun _ => 1) bound ⟨j,hj,lt_of_le_of_ne (bound j hj) hn⟩
      simp only [sum_const, smul_eq_mul, mul_one] at d
      omega
    exact Finset.eq_of_subset_of_card_le (by simpa [hx] using rem j hj) (by simp [v])

abbrev Gate := Option Bool

def permits (g : Gate) (x : Bool) : Prop := g = none ∨ g = some x

-- Rows i,j and columns x,y around one square. Only active edges count.
def risky (a b c d : Gate) : Prop :=
  ∃ k : Bool, permits a k ∧ permits b (!k) ∧ permits c (!k) ∧ permits d k

theorem three_free (g : Gate) : risky none g none none := by
  cases g with
  | none => exact ⟨true, by simp [permits]⟩
  | some b => exact ⟨!b, by simp [permits]⟩

-- Even with holes, a free cell outside all risky squares cannot be
-- part of an L of free cells whose fourth corner is present.
omit [DecidableEq α] in
theorem safe_shield (s : Finset α) (F H : α → Finset β) (g : α → β → Gate)
    (free : ∀ i ∈ s, ∀ x ∈ F i, g i x = none)
    (safe : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x ∈ F i, ∀ y ∈ F j,
      x ≠ y → x ∈ F j → y ∉ H i → ¬ risky (g i x) (g i y) (g j x) (g j y)) :
    Shield s F H := by
  intro i hi j hj ne x hx hx' y hy
  obtain ⟨ny,hy'⟩ := mem_erase.mp hy
  by_contra present
  apply safe i hi j hj ne x hx y hy' ny.symm hx' present
  rw [free i hi x hx,free j hj x hx',free j hj y hy']
  exact three_free _

theorem opposite (a d : Gate) (h : ¬ risky a none none d) :
    ∃ k : Bool, a = some k ∧ d = some (!k) := by
  cases a with
  | none =>
    cases d with
    | none => exact False.elim (h ⟨true,by simp [permits]⟩)
    | some v => exact False.elim (h ⟨v,by simp [permits]⟩)
  | some k =>
    refine ⟨k,rfl,?_⟩
    cases d with
    | none => exact False.elim (h ⟨k,by simp [permits]⟩)
    | some v =>
      by_cases eq : v = k
      · subst v
        exact False.elim (h ⟨k,by simp [permits]⟩)
      · cases v <;> cases k <;> simp_all

-- All cells off the two stars must have the same sign preference.
theorem core_polarity (s : Finset α) (t : Finset β) (F : α → Finset β)
    (hs : 3 ≤ s.card) (ht : 3 ≤ t.card)
    (inside : ∀ i ∈ s, F i ⊆ t) (h : Shield s F (fun _ => ∅))
    (eq : (∑ i ∈ s, (F i).card) + 2 = t.card + s.card)
    (g : α → β → Gate) (free : ∀ i ∈ s, ∀ x ∈ F i, g i x = none)
    (safe : ∀ i ∈ s, ∀ j ∈ s.erase i, ∀ x ∈ t, ∀ y ∈ t.erase x,
      ¬ risky (g i x) (g i y) (g j x) (g j y)) :
    ∃ i ∈ s, ∃ x ∈ t, ∃ k : Bool, g i x = some k ∧
      ∀ j ∈ s.erase i, ∀ y ∈ t.erase x, g j y = some (!k) := by
  obtain ⟨i,hi,x,hx,star,col⟩ := two_stars s t F hs ht inside h eq
  have each : ∀ j ∈ s.erase i, ∀ y ∈ t.erase x,
      ∃ k : Bool, g i x = some k ∧ g j y = some (!k) := by
    intro j hj y hy
    have b := safe i hi j hj x hx y hy
    rw [free i hi y (by rwa [star]), free j (mem_of_mem_erase hj) x (by rw [col j hj]; simp)] at b
    exact opposite _ _ b
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (s.erase i).card by rw [card_erase_of_mem hi]; omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (t.erase x).card by rw [card_erase_of_mem hx]; omega)
  obtain ⟨k,hk,_⟩ := each j hj y hy
  refine ⟨i,hi,x,hx,k,hk,?_⟩
  intro l hl z hz
  obtain ⟨k',hk',hh⟩ := each l hl z hz
  have := Option.some.inj (hk'.symm.trans hk)
  rwa [this] at hh

-- Every row of this construction has a forced common entry on
-- one side of each two-row comparison. No completion can alternate.
def layout (row col k : Bool) : Gate :=
  if row = col then some (if row then k else !k) else none

theorem layout_safe (a b c d k : Bool)
    (hr : ¬ (a = true ∧ b = true)) (hc : ¬ (c = true ∧ d = true)) :
    ¬ risky (layout a c k) (layout a d k) (layout b c k) (layout b d k) := by
  rintro ⟨u,h⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases k <;> cases u <;>
    simp [layout, permits] at hr hc h

-- Price book in units of 1/32 of work. A standard good link earns
-- 12 net, a free switch saves 2, and a risky edge loses at least 5.
theorem corner_risk : (1:ℚ)/8 * (1/2)^3 * 10 = 5/32 := by norm_num

theorem bad_pair (w : ℝ) (hw : w ≤ 41/4) : w - 21/2 ≤ -1/4 := by linarith

theorem missing_cost (n capacity holes free risk : ℕ)
    (hh : 0 < holes) (hc : holes ≤ capacity) (hn : 2 ≤ n)
    (h : free ≤ n + holes) :
    12*(capacity-holes)+2*(free+risk)+1 ≤ 12*capacity+2*(n-2)+5*risk := by omega

theorem complete_cost (n capacity free risk : ℕ) (hn : 2 ≤ n)
    (h : free+2 ≤ n) :
    12*capacity+2*(free+risk) ≤ 12*capacity+2*(n-2)+5*risk ∧
    (12*capacity+2*(free+risk) = 12*capacity+2*(n-2)+5*risk →
      risk = 0 ∧ free+2 = n) := by omega

-- Balanced classes maximise the number of productive pairs.
theorem balance_step (a b : ℕ) (h : a+1 < b) : a*b < (a+1)*(b-1) := by
  have e : b = b-1+1 := by omega
  have eq : (a+1)*(b-1) = a*b + (b-1) - a := by
    have t : a*(b-1)+a = a*b := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, ← e]
    rw [Nat.add_mul, one_mul]
    omega
  omega

theorem merge_gain (m n r s : ℕ) (h : 0 < m*s + r*n) :
    12*(m*n+r*s) + 2*(m+n+r+s) < 12*((m+r)*(n+s)) + 2*(m+n+r+s-2) := by
  rw [show (m+r)*(n+s) = m*n+r*s+(m*s+r*n) by ring]
  omega

theorem universal_cost (holes free capacity : ℕ) (present : holes ≤ capacity)
    (cover : free ≤ 3*holes) :
    12*(capacity-holes)+2*free+6*holes ≤ 12*capacity := by omega

-- Fix the core convention at zero. From a spoke the centre needs
-- either the ordinary offset p or its alternative 2-3p.
def offset (p flipped : Bool) : ℤ :=
  if flipped then (if p then -1 else 2) else (if p then 1 else 0)

theorem spoke_offset (p q keepOne : Bool) :
    offset q false - (if keepOne then offset p false - offset q false
      else offset q false - offset p false) =
    offset p (keepOne && (p ^^ q)) := by decide +revert

theorem pivot_match (p q u v : Bool) :
    offset q v - offset p u = offset p false - offset q false ↔
    (p ^^ u) = (q ^^ v) := by decide +revert

def agree (m : ℕ) : ℚ := (3/4:ℚ)^m + (1/4:ℚ)^m

theorem count_envelope (m n : ℕ) :
    (3/4:ℚ)^(m+n)/2 ≤ agree m * agree n / 2 ∧
    agree m * agree n / 2 ≤ 2*(3/4:ℚ)^(m+n) := by
  have bound (k : ℕ) : (1/4:ℚ)^k ≤ (3/4:ℚ)^k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) k
  unfold agree
  rw [pow_add]
  have hm := bound m
  have hn := bound n
  constructor
  · gcongr <;> linarith [show 0 ≤ (1/4:ℚ)^m by positivity,
                          show 0 ≤ (1/4:ℚ)^n by positivity]
  · have h := mul_le_mul (show (3/4:ℚ)^m + (1/4:ℚ)^m ≤ 2*(3/4:ℚ)^m by linarith)
      (show (3/4:ℚ)^n + (1/4:ℚ)^n ≤ 2*(3/4:ℚ)^n by linarith)
      (by positivity) (by positivity)
    linarith

-- A self-interested recruit. Two free links in its new row,
-- together with the incumbent pivot row, permit a checkerboard.
omit [DecidableEq β] in
theorem recruit_risk (pivot x y : β) (old fresh : β → Gate)
    (spokes : ∀ z, z ≠ pivot → old z = none)
    (ne : x ≠ y) (a : fresh x = none) (b : fresh y = none) :
    risky (old x) (old y) (fresh x) (fresh y) := by
  rw [a,b]
  by_cases h : x = pivot
  · rw [spokes y (by subst x; exact ne.symm)]
    cases old x with
    | none => exact ⟨true, by simp [permits]⟩
    | some k => exact ⟨k, by simp [permits]⟩
  · rw [spokes x h]
    exact three_free _

theorem recruit_cost (capacity holes free risk : ℕ) (present : holes ≤ capacity)
    (shield : free ≤ 1) :
    12*(capacity-holes)+2*(free+risk) ≤ 12*capacity+2+5*risk ∧
    (12*(capacity-holes)+2*(free+risk) = 12*capacity+2+5*risk →
      holes = 0 ∧ risk = 0 ∧ free = 1) := by omega

theorem recruit_polarity (k : Bool) (d : Gate) (safe : ¬ risky (some k) none none d) :
    d = some (!k) := by
  obtain ⟨r,h,hd⟩ := opposite _ _ safe
  rwa [← Option.some.inj h] at hd

-- The recruit may initially offer any gate on any link. At equality
-- in its own fuel bound all links exist, none are at risk, and at
-- least one is free. Testing against just the pivot row now suffices.
omit [DecidableEq β] in
theorem inherited_row (pivot : β) (k : Bool) (old fresh : β → Gate)
    (room : ∀ x, x ≠ pivot → ∃ y, y ≠ pivot ∧ x ≠ y)
    (cap : old pivot = some k) (spokes : ∀ x, x ≠ pivot → old x = none)
    (safe : ∀ x y, x ≠ y → ¬ risky (old x) (old y) (fresh x) (fresh y))
    (free : ∃ x, fresh x = none) :
    fresh pivot = none ∧ ∀ y, y ≠ pivot → fresh y = some (!k) := by
  obtain ⟨x,hx⟩ := free
  have ep : x = pivot := by
    by_contra ne
    obtain ⟨y,ny,xy⟩ := room x ne
    have s := safe x y xy
    rw [spokes x ne, spokes y ny, hx] at s
    cases e : fresh y with
    | none => exact s ⟨true, by simp [permits,e]⟩
    | some c => exact s ⟨c, by simp [permits,e]⟩
  subst x
  refine ⟨hx, ?_⟩
  intro y ny
  have s := safe pivot y (Ne.symm ny)
  rw [cap, spokes y ny, hx] at s
  exact recruit_polarity _ _ s

theorem side_choice (a b : ℕ) : 12*a+2 < 12*b+2 ↔ a < b := by omega

-- A consistent assignment on all but one site must include all
-- ordinary neighbours of at least one pivot. Conversely either
-- compatible pivot extends the entire core by one.
theorem subset_masses (a b : ℚ) :
    (1-a)*(1-b) + (a+b-a*b-a*b/2) + a*b/2 = 1 := by ring

end KitMesh
