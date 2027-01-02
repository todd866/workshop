import LoopContest

noncomputable section
namespace ShellContest
open OperatorNoise OperatorUpkeep LoopContest

variable {V : Type} [DecidableEq V]

/-- Every ridge of every member also belongs to some other member.
    Necessary for a closed triangulated manifold, weaker than manifoldness. -/
def covered (L : Finset (Finset V)) : Prop :=
  ∀ t ∈ L, ∀ x ∈ t, ∃ u ∈ L, u ≠ t ∧ t.erase x ⊆ u

theorem many (L : Finset (Finset V)) (t : Finset V) (ht : t ∈ L)
    (same : ∀ u ∈ L, u.card = t.card) (cov : covered L) :
    t.card + 1 ≤ L.card := by
  have pick (x : ↥t) : ∃ u : ↥(L.erase t), t.erase x.val ⊆ u.val := by
    obtain ⟨u,hu,ne,sub⟩ := cov t ht x.val x.property
    exact ⟨⟨u,Finset.mem_erase.mpr ⟨ne,hu⟩⟩,sub⟩
  choose f hf using pick
  have inj : Function.Injective f := by
    intro x y e
    by_contra ne
    have sub : t ⊆ (f x).val := by
      intro z hz
      by_cases h : z = x.val
      · rw [e]
        exact hf y (Finset.mem_erase.mpr ⟨fun a => ne (Subtype.ext (h.symm.trans a)),hz⟩)
      exact hf x (Finset.mem_erase.mpr ⟨h,hz⟩)
    obtain ⟨n,m⟩ := Finset.mem_erase.mp (f x).property
    exact n (Finset.eq_of_subset_of_card_le sub (same _ m).le).symm
  have z := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe,Finset.card_erase_of_mem ht] at z
  have := Finset.card_pos.mpr (show L.Nonempty from ⟨t,ht⟩)
  omega

theorem support (L : Finset (Finset V)) (h : ∀ t ∈ L, t.card = 4)
    (n : 2 ≤ L.card) (b : ℕ) (hb : 4*b ≤ (sites L).card) :
    4 ≤ (sites L).card-b ∧ ((sites L).card-b = 4 →
      (sites L).card = 5 ∧ ((sites L).powersetCard 4 \ L).card = 5-L.card ∧ L.card ≤ 5) := by
  have sub : L ⊆ (sites L).powersetCard 4 := by
    intro t ht
    exact Finset.mem_powersetCard.mpr ⟨fun v hv =>
      Finset.mem_biUnion.mpr ⟨t,ht,hv⟩,h t ht⟩
  have e := Finset.card_le_card sub
  rw [Finset.card_powersetCard] at e
  have v : 5 ≤ (sites L).card := by
    by_contra! k
    have w := Nat.choose_le_choose 4 (show (sites L).card ≤ 4 by omega)
    norm_num at w
    omega
  refine ⟨by omega,fun r => ?_⟩
  have q : (sites L).card = 5 := by omega
  rw [Finset.card_sdiff_of_subset sub,Finset.card_powersetCard,q]
  rw [q] at e
  norm_num at e ⊢
  exact e

theorem freeTail (j k : ℕ) (c H : ℝ) (hj : 3 ≤ j) (hk : j ≤ k)
    (l : 0 ≤ c) (z : 0 ≤ H) : growthCap k c H ≤ ceiling j 0 := by
  apply le_trans (LoopContest.mono k c 0 H l z)
  have q : growthCap k c 0 = ceiling k 0 := by simp [growthCap,ceiling]
  rw [q]
  have h : (3:ℝ) ≤ j := by exact_mod_cast hj
  exact tailBound j k 0 hj (by linarith) hk

theorem rate4 (c : ℝ) (u : c ≤ 4) :
    growthCap 4 c 4 = (20-4*c)*(3/32) := by
  norm_num [growthCap,retain,Nat.factorial]
  rw [max_eq_right (by linarith)]
  ring

theorem rate5 (c : ℝ) (u : c ≤ 4) :
    growthCap 5 c 4 = (30-4*c)*(24/625) := by
  norm_num [growthCap,retain,Nat.factorial]
  rw [max_eq_right (by linarith)]
  ring

theorem cross45 (c : ℝ) (u : c ≤ 4) :
    growthCap 5 c 4 - growthCap 4 c 4 = (1107*c-3615)/5000 := by
  rw [rate4 c u,rate5 c u]
  ring

theorem replacement (c : ℝ) (u : c ≤ 4) :
    1 ≤ growthCap 4 c 4 ↔ c ≤ 7/3 := by
  rw [rate4 c u]
  constructor <;> intro <;> linarith

/-- Over all prices: five or more lose to four or fall below replacement. -/
theorem barrier (k : ℕ) (c H : ℝ) (n : 5 ≤ k) (l : 0 ≤ c) (z : 4 ≤ H)
    (alive : 1 ≤ growthCap k c H) : growthCap k c H < growthCap 4 c 4 := by
  by_cases e : k = 5
  · subst k
    have h := LoopContest.mono 5 c 4 H l z
    have low : c < 1 := by
      by_contra! q
      have d : growthCap 5 c 4 ≤ growthCap 5 1 4 := by
        unfold growthCap
        exact mul_le_mul_of_nonneg_right (max_le_max le_rfl (by linarith))
          (by norm_num [retain,Nat.factorial])
      have := rate5 1 (by norm_num)
      linarith
    linarith [cross45 c (by linarith)]
  have d := freeTail 6 k c H (by decide) (by omega) l (by linarith)
  have v : ceiling 6 0 < 1 := by norm_num [ceiling,retain,Nat.factorial]
  linarith

theorem noClosedWinner (L : Finset (Finset V)) (ne : L.Nonempty)
    (h : ∀ t ∈ L, t.card = 4) (cov : covered L)
    (b : ℕ) (hb : 4*b ≤ (sites L).card) (c g : ℝ) (l : 0 ≤ c)
    (cap : g ≤ growthCap L.card c ((sites L).card-b : ℕ)) (alive : 1 ≤ g) :
    g < growthCap 4 c 4 := by
  obtain ⟨t,ht⟩ := ne
  have n := many L t ht (fun u hu => (h u hu).trans (h t ht).symm) cov
  rw [h t ht] at n
  exact lt_of_le_of_lt cap (barrier _ _ _ n l
    (by exact_mod_cast (support L h (by omega) b hb).1) (alive.trans cap))

theorem sharp (k : ℕ) (c H : ℝ) (n : 5 ≤ k) (l : 0 ≤ c) (z : 4 ≤ H)
    (win : growthCap 4 c 4 ≤ growthCap k c H) : growthCap k c H ≤ 80/123 := by
  by_cases e : k = 5
  · subst k
    apply le_trans (LoopContest.mono 5 c 4 H l z)
    by_cases u : c ≤ 4
    · linarith [LoopContest.mono 5 c 4 H l z,cross45 c u,rate5 c u]
    have d : growthCap 5 c 4 ≤ growthCap 5 4 4 := by
      unfold growthCap
      exact mul_le_mul_of_nonneg_right (max_le_max le_rfl (by linarith))
        (by norm_num [retain,Nat.factorial])
    linarith [rate5 4 (by norm_num)]
  apply le_trans (freeTail 6 k c H (by decide) (by omega) l (by linarith))
  norm_num [ceiling,retain,Nat.factorial]

theorem needed (k : ℕ) (c H s : ℝ) (n : 5 ≤ k) (l : 0 ≤ c) (z : 4 ≤ H)
    (win : growthCap 4 c 4 ≤ growthCap k c H) (hs : 0 ≤ s)
    (alive : 1 ≤ s * growthCap k c H) : 123/80 ≤ s := by
  linarith [mul_le_mul_of_nonneg_left (sharp k c H n l z win) hs]

theorem tie :
    growthCap 4 (1205/369) 4 = 80/123 ∧ growthCap 5 (1205/369) 4 = 80/123 := by
  norm_num [growthCap,retain,Nat.factorial]

theorem smaller (k : ℕ) (c H : ℝ) (hk : 0 < k) (low : k ≤ 3)
    (l : 57/37 < c) (u : c ≤ 4) (one : k = 1 → 3 ≤ H)
    (rest : 2 ≤ k → 4 ≤ H) : growthCap k c H < growthCap 4 c 4 := by
  rw [rate4 c u]
  interval_cases k
  · apply lt_of_le_of_lt (LoopContest.mono 1 c 3 H (by linarith) (one rfl))
    norm_num [growthCap,retain,Nat.factorial]
    constructor <;> linarith
  · apply lt_of_le_of_lt (LoopContest.mono 2 c 4 H (by linarith) (rest (by decide)))
    norm_num [growthCap,retain,Nat.factorial]
    rw [max_def]
    split <;> linarith
  · apply lt_of_le_of_lt (LoopContest.mono 3 c 4 H (by linarith) (rest (by decide)))
    norm_num [growthCap,retain,Nat.factorial]
    rw [max_def]
    split <;> linarith

theorem larger (k : ℕ) (c H : ℝ) (hk : 6 ≤ k) (l : 0 ≤ c) (u : c ≤ 4)
    (z : 4 ≤ H) : growthCap k c H < growthCap 5 c 4 := by
  rw [rate5 c u]
  by_cases e : k = 6
  · subst k
    apply lt_of_le_of_lt (LoopContest.mono 6 c 4 H l z)
    norm_num [growthCap,retain,Nat.factorial]
    rw [max_def]
    split <;> linarith
  apply lt_of_le_of_lt (freeTail 7 k c H (by decide) (by omega) l (by linarith))
  norm_num [ceiling,retain,Nat.factorial]
  linarith

theorem classifyShells (k : ℕ) (c H : ℝ) (hk : 0 < k)
    (l : 57/37 < c) (u : c ≤ 4) (one : k = 1 → 3 ≤ H)
    (rest : 2 ≤ k → 4 ≤ H)
    (a : growthCap 4 c 4 ≤ growthCap k c H)
    (d : growthCap 5 c 4 ≤ growthCap k c H) :
    H = 4 ∧ ((k = 4 ∧ c ≤ 1205/369) ∨ (k = 5 ∧ 1205/369 ≤ c)) := by
  have lo : 4 ≤ k := by
    by_contra! e
    exact (smaller k c H hk (by omega) l u one rest).not_ge a
  have hi : k ≤ 5 := by
    by_contra! e
    exact (larger k c H e (by linarith) u (rest (by omega))).not_ge d
  have r := rest (by omega)
  have w : k = 4 ∨ k = 5 := by omega
  have eq : H = 4 := by
    by_contra q
    have v : growthCap k c H < growthCap k c 4 := by
      unfold growthCap
      apply mul_lt_mul_of_pos_right _ (by rcases w with rfl|rfl <;> norm_num [retain,Nat.factorial])
      apply lt_of_lt_of_le _ (le_max_right _ _)
      apply max_lt
      · rcases w with rfl|rfl <;> norm_num <;> linarith
      · exact sub_lt_sub_left (mul_lt_mul_of_pos_left (lt_of_le_of_ne r (Ne.symm q)) (by linarith)) _
    rcases w with rfl|rfl
    · exact v.not_ge a
    · exact v.not_ge d
  subst H
  refine ⟨rfl,?_⟩
  have e := cross45 c u
  rcases w with rfl|rfl
  · exact Or.inl ⟨rfl,by linarith⟩
  · exact Or.inr ⟨rfl,by linarith⟩

theorem oldPrice :
    growthCap 4 (12/5) 4 = 39/40 ∧ growthCap 5 (12/5) 4 = 2448/3125 := by
  norm_num [growthCap,retain,Nat.factorial]

theorem arrangement (L : Finset (Finset V)) (h : ∀ t ∈ L, t.card = 4)
    (n : 2 ≤ L.card) (b : ℕ) (hb : 4*b ≤ (sites L).card)
    (c : ℝ) (l : 57/37 < c) (u : c ≤ 4)
    (a : growthCap 4 c 4 ≤ growthCap L.card c ((sites L).card-b : ℕ))
    (d : growthCap 5 c 4 ≤ growthCap L.card c ((sites L).card-b : ℕ)) :
    (sites L).card = 5 ∧
    ((c ≤ 1205/369 ∧ ((sites L).powersetCard 4 \ L).card = 1) ∨
     (1205/369 ≤ c ∧ L = (sites L).powersetCard 4)) := by
  have r := support L h n b hb
  obtain ⟨e,w⟩ := classifyShells L.card c ((sites L).card-b : ℕ)
    (by omega) l u (by intro; omega) (fun _ => by exact_mod_cast r.1) a d
  obtain ⟨v,m,_⟩ := r.2 (by exact_mod_cast e)
  refine ⟨v,?_⟩
  rcases w with ⟨k,p⟩|⟨k,p⟩
  · exact Or.inl ⟨p,by omega⟩
  · refine Or.inr ⟨p,Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · intro t ht
      exact Finset.mem_powersetCard.mpr ⟨fun x hx =>
        Finset.mem_biUnion.mpr ⟨t,ht,hx⟩,h t ht⟩
    · rw [Finset.card_powersetCard,v,k]
      decide

theorem benchmarks :
    growthCap 4 2 4 = 9/8 ∧ growthCap 4 (10/3) 4 = 5/8 ∧
    growthCap 5 (10/3) 4 = 16/25 := by
  norm_num [growthCap,retain,Nat.factorial]

end ShellContest
