import Mathlib

namespace KitCarrier

-- Four trials cross the complementary starts on one side with
-- complementary latches. A paid switch moves exactly once.
def moves (different latch want : Bool) : ℤ :=
  if different && (latch ^^ want) then 1 else 0

theorem packet_fee (d l w : Bool) :
    moves d l w + moves d (!l) w + moves (!d) l w + moves (!d) (!l) w = 1 := by
  decide +revert

-- 64 tickets per fresh cell, 338 to open and sense, eight per move.
theorem packet_work (links free : ℤ) :
    64*(22*links) - 4*338*links - 8*(links-free) = 48*links+8*free := by ring

theorem probe_cut (cells movesPaid : ℤ) (bad : cells ≤ 16) (fee : 0 ≤ movesPaid) :
    64*cells - 4*338 - 8*movesPaid < 0 := by omega

theorem founder_default (links free lost : ℤ) (h : links ≤ 9)
    (d : free ≤ links) (cycle : 20 ≤ lost) : 48*links+8*free-64*lost < 0 := by omega

theorem founder_score (links free : ℕ) (h : links ≤ 9) (d : free ≤ links)
    (safe : links = 9 → free ≤ 4) :
    48*links+8*free ≤ 464 ∧ (48*links+8*free = 464 → links = 9 ∧ free = 4) := by
  omega

theorem branch_default (b free lost : ℤ) (h : 0 < b)
    (d : free ≤ b) (jam : 4*b ≤ lost) : 48*b+8*free-64*lost < 0 := by omega

theorem solvent (b free : ℤ) (h : 0 < b) (d : 0 ≤ free) : 0 < 48*b+8*free := by omega

-- A strategy may choose a distinct action for every reading. Each
-- accepted placement must return its own capital. There is no
-- restriction on how the first one-bit signal is named.
variable {ι : Type*}

def valid (s : Finset ι) (tag : ι → ℕ) (net : ι → ℤ) (f : ℕ → Bool) : Prop :=
  ∀ i ∈ s, f (tag i) = true → 0 < net i

def gain (s : Finset ι) (tag : ι → ℕ) (net : ι → ℤ) (f : ℕ → Bool) : ℤ :=
  ∑ i ∈ s, if f (tag i) then net i else 0

def wins (s : Finset ι) (tag : ι → ℕ) (net : ι → ℤ) (f : ℕ → Bool) : Prop :=
  valid s tag net f ∧ ∀ g, valid s tag net g → gain s tag net g ≤ gain s tag net f

theorem chosen (s : Finset ι) (tag : ι → ℕ) (net : ι → ℤ) (f : ℕ → Bool)
    (win : wins s tag net f) (x : ι) (hx : x ∈ s) :
    f (tag x) = true ↔ ∀ i ∈ s, tag i = tag x → 0 < net i := by
  constructor
  · intro a i hi e
    exact win.1 i hi (e.symm ▸ a)
  intro allGood
  by_contra no
  let g := fun n => if n = tag x then true else f n
  have ok : valid s tag net g := by
    intro i hi on
    by_cases h : tag i = tag x
    · exact allGood i hi h
    exact win.1 i hi (by simpa [g,h] using on)
  apply not_lt.mpr (win.2 g ok)
  unfold gain
  apply Finset.sum_lt_sum
  · intro i hi
    by_cases h : tag i = tag x
    · simpa [g,h,no] using (allGood i hi h).le
    simp [g,h]
  · exact ⟨x,hx,by simpa [g,no] using allGood x hx rfl⟩

theorem invitation (s : Finset ι) (tag : ι → ℕ) (net : ι → ℤ) (f : ℕ → Bool)
    (win : wins s tag net f)
    (bad : ∀ d : ℕ, d < 2 → ∃ i ∈ s, tag i = d ∧ net i ≤ 0)
    (safe : ∀ i ∈ s, 2 ≤ tag i → 0 < net i)
    (x : ι) (hx : x ∈ s) : f (tag x) = true ↔ 2 ≤ tag x := by
  rw [chosen s tag net f win x hx]
  constructor
  · intro h
    by_contra! low
    obtain ⟨i,hi,e,loss⟩ := bad (tag x) low
    exact (not_lt.mpr loss) (h i hi e)
  · intro h i hi e
    exact safe i hi (e.symm ▸ h)

-- Growth bounds. n counts the sites present, not a duration.
theorem independent_seed :
    (20:ℚ)/512 * (18/3^9) = 5/139968 := by norm_num

theorem miss_power (p : ℝ) (n : ℕ) (hp : p ≤ 1) :
    (1-p)^n ≤ Real.exp (-(n:ℝ)*p) := by
  have h : 1-p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have t := pow_le_pow_left₀ (by linarith) h n
  rw [← Real.exp_nat_mul] at t
  convert t using 2
  ring

theorem block_miss (n : ℕ) :
    (1-(1:ℝ)/256)^(1024*n) ≤ (1/50:ℝ)^n := by
  rw [pow_mul]
  refine pow_le_pow_left₀ (by positivity) ((miss_power _ _ (by norm_num)).trans ?_) _
  rw [show -(↑(1024:ℕ):ℝ)*(1/256) = -4 by norm_num, Real.exp_neg]
  have e : (27:ℝ)/10 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have t := pow_le_pow_left₀ (by norm_num) e.le 4
  rw [← Real.exp_nat_mul] at t
  norm_num at t
  rw [inv_le_comm₀ (by positivity) (by positivity)]
  norm_num
  linarith

theorem founder_miss :
    (1-(5:ℝ)/139968)^524288 ≤ 1/50000000 := by
  apply (miss_power _ _ (by norm_num)).trans
  have h : -(↑(524288:ℕ):ℝ)*(5/139968) ≤ -18 := by norm_num
  apply (Real.exp_le_exp.mpr h).trans
  rw [Real.exp_neg]
  have e : (27:ℝ)/10 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have t := pow_le_pow_left₀ (by norm_num) e.le 18
  rw [← Real.exp_nat_mul] at t
  norm_num at t
  rw [inv_le_comm₀ (by positivity) (by positivity)]
  norm_num
  linarith

theorem stage_union (m : ℕ) :
    (∑ i ∈ Finset.range m, 3*(1/50:ℝ)^(6+i)) ≤ 3*(1/50:ℝ)^6 * (50/49) := by
  have e (i : ℕ) : 3*(1/50:ℝ)^(6+i) = 3*(1/50:ℝ)^6*(1/50:ℝ)^i := by
    rw [pow_add]; ring
  simp_rw [e]
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1/50:ℝ) ≠ 1)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_iff_of_neg (by norm_num : (1/50:ℝ)-1 < 0)]
  linarith [show 0 ≤ (1/50:ℝ)^m by positivity]

theorem jam_miss (n : ℕ) :
    (1-(1:ℝ)/64)^(1024*n) ≤ (1/50:ℝ)^(4*n) := by
  apply le_trans _ (block_miss (4*n))
  rw [show 1024*(4*n) = 4*(1024*n) by ring, pow_mul (1-1/256:ℝ) 4 (1024*n)]
  exact pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1-1/64)
    (by norm_num : (1:ℝ)-1/64 ≤ (1-1/256:ℝ)^4) (1024*n)

theorem bound :
    (1:ℝ)/50000000 + 524288*(1/50:ℝ)^(4*6) + 3*(1/50:ℝ)^6*(50/49)
      < 1/10000000 := by norm_num

-- Read variations in order without changing the posting law.
-- Equal queue profiles imply equal readiness at equal counts, and
-- an enabled leading member always implies an enabled laggard.
def ready (x B : ℕ) (cap : ι → ℤ) : Prop :=
  x < B ∧ ∀ j, (x:ℤ) ≤ cap j

def allowed (x y : ℕ) (first : Bool) : Prop :=
  x < y ∨ (x = y ∧ first = true)

theorem arbiter_progress (x y B : ℕ) (cap : ι → ℤ) (first : Bool)
    (h : ready x B cap ∨ ready y B cap) :
    (ready x B cap ∧ allowed x y first) ∨
    (ready y B cap ∧ allowed y x (!first)) := by
  have sub (i j : ℕ) (le : i ≤ j) (r : ready j B cap) : ready i B cap :=
    ⟨lt_of_le_of_lt le r.1, fun k => le_trans (by exact_mod_cast le) (r.2 k)⟩
  rcases lt_trichotomy x y with lt | eq | gt
  · exact Or.inl ⟨h.elim id (sub _ _ lt.le), Or.inl lt⟩
  · subst y
    cases first
    · exact Or.inr ⟨h.elim id id, Or.inr ⟨rfl,rfl⟩⟩
    · exact Or.inl ⟨h.elim id id, Or.inr ⟨rfl,rfl⟩⟩
  · exact Or.inr ⟨h.elim (sub _ _ gt.le) id, Or.inl gt⟩

theorem tie (x : ℕ) (first : Bool) :
    (allowed x x first ↔ first = true) ∧
    (allowed x x (!first) ↔ first = false) := by cases first <;> simp [allowed]

theorem catch_up (x : ℕ) (f g : Bool) :
    ¬ allowed (x+1) x f ∧ allowed x (x+1) g := by simp [allowed]

-- If ready, every offer already posted at this port has settled.
theorem prior_visits (x y : ℕ) (q : ℤ) (hq : -1 ≤ q ∧ q ≤ 1)
    (r : q + (x:ℤ) ≤ y) :
    (if q = 0 then 1 else 0) +
        min (x + if q = 1 then 1 else 0) (y + if q = -1 then 1 else 0) =
      x + if q = -1 then 0 else 1 := by
  split_ifs <;> omega

-- At post number x+1 the port has already advanced x times, or
-- x-1 times if its initial offer was skipped. Record who goes first.
def leads (m z lag x : ℕ) : Prop := (z + (x-lag)) % m = 0

theorem read_phase (m u v lag : ℕ) (m4 : m ≤ 4) (l : lag ≤ 1)
    (hu : u < m) (hv : v < m)
    (h : ∀ x < 5, leads m u lag x ↔ leads m v lag x) : u = v := by
  by_cases z : u = 0
  · subst u
    have q := (h 0 (by omega)).mp (by simp [leads])
    simpa [leads, Nat.mod_eq_of_lt hv] using q.symm
  let x := lag + (m-u)
  have e : x - lag = m-u := by unfold x; omega
  have t : leads m u lag x := by
    unfold leads
    rw [e, show u + (m-u) = m by omega, Nat.mod_self]
  have q := (h x (by unfold x; omega)).mp t
  unfold leads at q
  rw [e] at q
  interval_cases m <;> omega

-- Reading only relative order at each pair suffices. This does
-- not presume any global schedule or numeric arrival timestamps.
theorem read_all (m lag : ι → ℕ) (m4 : ∀ i, m i ≤ 4) (l : ∀ i, lag i ≤ 1) :
    Function.Injective (fun z : (i : ι) → Fin (m i) =>
      fun i (x : Fin 5) => leads (m i) (z i).val (lag i) x.val) := by
  intro u v eq
  funext i
  apply Fin.ext
  apply read_phase _ _ _ _ (m4 i) (l i) (u i).isLt (v i).isLt
  intro x hx
  exact Iff.of_eq (congrFun (congrFun eq i) (⟨x,hx⟩ : Fin 5))

theorem after_lag (m z lag x : ℕ) (l : lag ≤ x) :
    leads m z lag (x+m) ↔ leads m z lag x := by
  unfold leads
  rw [show z+(x+m-lag) = z+(x-lag)+m by omega, Nat.add_mod_right]

theorem many_pairs (n a b c d e f : ℕ) (pop : n = a+b+c+d+e+f+2) :
    n ≤ 2*(a/2+b/2+c/2+d/2+e/2+f/2)+8 := by omega

theorem same_count (x h : ℤ) : (x+1)-h = (x-h)+1 := by omega

-- One read from the existing bank after service. Receiver offsets are
-- normalised to zero by relabelling the second coordinate.
def fresh (m r visits z i j : ℕ) : Bool :=
  !(List.range visits).any (fun t => (z+t)%m == i && t%r == j)

def hits (m r visits i j : ℕ) : ℕ :=
  ((List.range m).filter (fun z => fresh m r visits z i j)).length

-- "ceiling" is the number of sender offsets on which the best
-- single address succeeds. The address (0,r-1) attains it.
def bestBlind (m r visits ceiling : ℕ) : Prop :=
  hits m r visits 0 (r-1) = ceiling ∧
  ∀ i ∈ List.range m, ∀ j ∈ List.range r, hits m r visits i j ≤ ceiling

instance (m r visits ceiling : ℕ) : Decidable (bestBlind m r visits ceiling) := by
  unfold bestBlind
  infer_instance

theorem blind_table :
    bestBlind 2 3 5 1 ∧ bestBlind 2 3 6 0 ∧
    bestBlind 3 2 5 1 ∧ bestBlind 3 2 6 0 ∧
    bestBlind 3 4 5 2 ∧ bestBlind 3 4 6 2 ∧
    bestBlind 4 3 5 3 ∧ bestBlind 4 3 6 2 := by decide

-- The next address, computed after decoding z, is fresh exactly
-- when the reachable bank has not already been exhausted.
def nextWorks (m r visits : ℕ) : Prop :=
  ∀ z ∈ List.range m,
    fresh m r visits z ((z+visits)%m) (visits%r) = decide (visits < m*r)

instance (m r visits : ℕ) : Decidable (nextWorks m r visits) := by
  unfold nextWorks
  infer_instance

theorem decoded_table :
    nextWorks 2 3 5 ∧ nextWorks 2 3 6 ∧ nextWorks 3 2 5 ∧ nextWorks 3 2 6 ∧
    nextWorks 3 4 5 ∧ nextWorks 3 4 6 ∧ nextWorks 4 3 5 ∧ nextWorks 4 3 6 := by decide

end KitCarrier
