import OperatorNoise

noncomputable section
namespace LoopContest
open OperatorNoise OperatorUpkeep

variable {V : Type} [DecidableEq V]

/-- Used sites only. A loop is represented by the three vertices it touches. -/
def sites (L : Finset (Finset V)) := L.biUnion id

theorem inside (L : Finset (Finset V)) (h : ∀ t ∈ L, t.card = 3) :
    L ⊆ (sites L).powersetCard 3 := by
  intro t ht
  exact Finset.mem_powersetCard.mpr ⟨fun v hv =>
    Finset.mem_biUnion.mpr ⟨t,ht,hv⟩,h t ht⟩

theorem needFour (L : Finset (Finset V)) (h : ∀ t ∈ L, t.card = 3)
    (n : 2 ≤ L.card) : 4 ≤ (sites L).card := by
  have e := Finset.card_le_card (inside L h)
  rw [Finset.card_powersetCard] at e
  by_contra! k
  have w := Nat.choose_le_choose 3 (show (sites L).card ≤ 3 by omega)
  norm_num at w
  omega

omit [DecidableEq V] in
/-- For the partition into connected components of the used graph,
    the entropy premise is v - components. Each part contains a loop. -/
theorem componentBound (C : Finset (Finset V)) (v : ℕ)
    (cover : ∑ t ∈ C, t.card = v) (sz : ∀ t ∈ C, 3 ≤ t.card) :
    3*C.card ≤ v := by
  simpa [cover,mul_comm] using Finset.sum_le_sum sz

theorem rankBound (v b : ℕ) (hv : 4 ≤ v) (hb : 3*b ≤ v) :
    3 ≤ v-b ∧ (v-b = 3 → v = 4 ∧ b = 1) := by omega

theorem shell (L : Finset (Finset V)) (h : ∀ t ∈ L, t.card = 3)
    (n : L.card = 4) (b : ℕ) (hb : 3*b ≤ (sites L).card)
    (rank : (sites L).card-b = 3) :
    (sites L).card = 4 ∧ L = (sites L).powersetCard 3 := by
  have v := ((rankBound _ _ (needFour L h (by omega)) hb).2 rank).1
  refine ⟨v,Finset.eq_of_subset_of_card_le (inside L h) ?_⟩
  rw [Finset.card_powersetCard,v,n]
  decide

theorem openShell (L : Finset (Finset V)) (h : ∀ t ∈ L, t.card = 3)
    (n : L.card = 3) (b : ℕ) (hb : 3*b ≤ (sites L).card)
    (rank : (sites L).card-b = 3) :
    (sites L).card = 4 ∧ ((sites L).powersetCard 3 \ L).card = 1 := by
  have v := ((rankBound _ _ (needFour L h (by omega)) hb).2 rank).1
  refine ⟨v,?_⟩
  rw [Finset.card_sdiff_of_subset (inside L h),Finset.card_powersetCard,v,n]
  decide

theorem mono (k : ℕ) (c h H : ℝ) (hc : 0 ≤ c) (e : h ≤ H) :
    growthCap k c H ≤ growthCap k c h := by
  unfold growthCap
  exact mul_le_mul_of_nonneg_right (max_le_max le_rfl (by nlinarith)) (by unfold retain; positivity)

theorem threeRate (c : ℝ) (u : c < 28/9) :
    growthCap 3 c 3 = (12-3*c)*(2/9) := by
  norm_num [growthCap,retain,Nat.factorial]
  rw [max_eq_right (by linarith)]
  ring

theorem fourRate (c : ℝ) (u : c < 28/9) :
    growthCap 4 c 3 = (20-3*c)*(3/32) := by
  norm_num [growthCap,retain,Nat.factorial]
  rw [max_eq_right (by linarith)]
  ring

theorem cross (c : ℝ) (u : c < 28/9) :
    growthCap 4 c 3 - growthCap 3 c 3 = (37*c-76)/96 := by
  rw [threeRate c u,fourRate c u]
  ring

theorem viable (c : ℝ) (u : c < 28/9) : 1 < growthCap 4 c 3 := by
  rw [fourRate c u]
  linarith

theorem small (k : ℕ) (c H : ℝ) (hk : k = 1 ∨ k = 2)
    (hz : (k:ℝ)+1 ≤ H) (l : 2/5 < c) (u : c < 28/9) :
    growthCap k c H < growthCap 3 c 3 := by
  apply lt_of_le_of_lt (mono k c _ H (by linarith) hz)
  rw [threeRate c u]
  rcases hk with rfl|rfl
  · norm_num [growthCap,retain,Nat.factorial]
    constructor <;> linarith
  · norm_num [growthCap,retain,Nat.factorial]
    rw [max_def]
    split <;> linarith

theorem large (k : ℕ) (c H : ℝ) (hk : 5 ≤ k) (hz : 3 ≤ H)
    (l : 2/5 < c) (u : c < 28/9) : growthCap k c H < growthCap 4 c 3 := by
  by_cases e : k = 5
  · subst k
    apply lt_of_le_of_lt (mono 5 c _ H (by linarith) hz)
    rw [fourRate c u]
    norm_num [growthCap,retain,Nat.factorial]
    rw [max_def]
    split <;> linarith
  apply lt_trans _ (viable c u)
  apply lt_of_le_of_lt (mono k c 0 H (by linarith) (by linarith))
  have q : growthCap k c 0 = ceiling k 0 := by simp [growthCap,ceiling]
  rw [q]
  apply lt_of_le_of_lt (tailBound 6 k 0 (by decide) (by norm_num) (by omega))
  norm_num [ceiling,retain,Nat.factorial]

theorem strictRank (k : ℕ) (c H : ℝ) (hk : k = 3 ∨ k = 4)
    (hz : 3 < H) (l : 2/5 < c) (u : c < 28/9) :
    growthCap k c H < growthCap k c 3 := by
  unfold growthCap
  apply mul_lt_mul_of_pos_right _ (by rcases hk with rfl|rfl <;> norm_num [retain,Nat.factorial])
  apply lt_of_lt_of_le _ (le_max_right _ _)
  apply max_lt
  · rcases hk with rfl|rfl <;> norm_num <;> linarith
  · nlinarith

/-- A contender reaching both benchmark scores must attain the minimum
    rank. This allows arbitrary smaller actual payoffs below the ceiling. -/
theorem classify (k : ℕ) (c H : ℝ) (hk : 1 ≤ k)
    (hz : k = 1 → 2 ≤ H) (hp : 2 ≤ k → 3 ≤ H)
    (l : 2/5 < c) (u : c < 28/9)
    (a : growthCap 3 c 3 ≤ growthCap k c H)
    (b : growthCap 4 c 3 ≤ growthCap k c H) :
    H = 3 ∧ ((k = 3 ∧ c ≤ 76/37) ∨ (k = 4 ∧ 76/37 ≤ c)) := by
  have hi : k < 5 := by
    by_contra! e
    exact (large k c H e (hp (by omega)) l u).not_ge b
  have lo : 3 ≤ k := by
    by_contra! e
    have d : k = 1 ∨ k = 2 := by omega
    apply (small k c H d _ l u).not_ge a
    rcases d with rfl|rfl
    · norm_num; exact hz rfl
    · norm_num; exact hp (by decide)
  have w : k = 3 ∨ k = 4 := by omega
  have r := hp (by omega)
  have eq : H = 3 := by
    by_contra q
    have v := strictRank k c H w (lt_of_le_of_ne r (Ne.symm q)) l u
    rcases w with rfl|rfl
    · exact v.not_ge a
    · exact v.not_ge b
  subst H
  refine ⟨rfl,?_⟩
  have d := cross c u
  rcases w with rfl|rfl
  · exact Or.inl ⟨rfl,by linarith⟩
  · exact Or.inr ⟨rfl,by linarith⟩

theorem trap (c : ℝ) (l : 76/37 < c) (u : c < 28/9) :
    growthCap 1 c 2 = 0 ∧ growthCap 2 c 3 = 0 ∧
    1 < growthCap 4 c 3 ∧ growthCap 3 c 3 < growthCap 4 c 3 := by
  refine ⟨?_,?_,viable c u,by linarith [cross c u]⟩
  · norm_num [growthCap,retain]
    linarith
  · norm_num [growthCap,retain,Nat.factorial]
    linarith

theorem samePrice (c : ℝ) (l : 3/5 < c) (u : c < 1) :
    growthCap 4 c 3 < growthCap 3 c 3 := by
  linarith [cross c (by linarith)]

theorem bridge (c : ℝ) (l : 76/37 < c) (u : c < 5/2) :
    1 < growthCap 3 c 3 ∧ growthCap 3 c 3 < growthCap 4 c 3 := by
  exact ⟨by rw [threeRate c (by linarith)]; linarith,(trap c l (by linarith)).2.2.2⟩

/-- An explicit four-move harvester. Labels only witness feasibility. -/
abbrev Patch := Fin 3 × Fin 17
def move4 (i : Fin 4) (x : Patch) : Patch :=
  (x.1+1, 4*x.2 + (i.castLE (by decide) : Fin 17))
def undo4 (i : Fin 4) (x : Patch) : Patch :=
  (x.1-1, 13*(x.2 - (i.castLE (by decide) : Fin 17)))

theorem invert : ∀ i : Fin 4, ∀ x : Patch,
    undo4 i (move4 i x) = x ∧ move4 i (undo4 i x) = x := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2200000 in
theorem harvest : ∀ x : Patch, fresh move4 x = 20 := by decide

/-- A team reaching both benchmark multipliers, given its graph accounting. -/
theorem geometry (L : Finset (Finset V)) (h : ∀ t ∈ L, t.card = 3)
    (n : 2 ≤ L.card) (b : ℕ) (hb : 3*b ≤ (sites L).card)
    (c : ℝ) (l : 2/5 < c) (u : c < 28/9)
    (a : growthCap 3 c 3 ≤ growthCap L.card c ((sites L).card-b : ℕ))
    (d : growthCap 4 c 3 ≤ growthCap L.card c ((sites L).card-b : ℕ)) :
    (sites L).card = 4 ∧
    ((c ≤ 76/37 ∧ ((sites L).powersetCard 3 \ L).card = 1) ∨
     (76/37 ≤ c ∧ L = (sites L).powersetCard 3)) := by
  have r := rankBound _ _ (needFour L h n) hb
  obtain ⟨e, w⟩ := classify L.card c ((sites L).card-b : ℕ)
    (by omega) (by intro; omega) (fun _ => by exact_mod_cast r.1) l u a d
  have key : (sites L).card-b = 3 := by exact_mod_cast e
  refine ⟨(r.2 key).1,?_⟩
  rcases w with ⟨k,p⟩|⟨k,p⟩
  · exact Or.inl ⟨p,(openShell L h k b hb key).2⟩
  · exact Or.inr ⟨p,(shell L h k b hb key).2⟩

theorem separateReset (k : ℕ) (hk : 0 < k) :
    growthCap k (12/5) (2*k) < 1 := by
  by_cases e : 6 ≤ k
  · apply lt_of_le_of_lt (mono k (12/5) 0 (2*k) (by norm_num) (by positivity))
    have q : growthCap k (12/5) 0 = ceiling k 0 := by simp [growthCap,ceiling]
    rw [q]
    apply lt_of_le_of_lt (tailBound 6 k 0 (by decide) (by norm_num) e)
    norm_num [ceiling,retain,Nat.factorial]
  have : k ≤ 5 := by omega
  interval_cases k <;> norm_num [growthCap,retain,Nat.factorial]

end LoopContest
