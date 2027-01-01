import KitBirth

/-! When is an optimal local count necessarily global? Positions in the
waveform use zero-based indexing. A release at read k uses position k+1. -/
namespace KitRematch

open KitBirth

def mark (x r : Bool) : ℕ := if x = r then 1 else 0

theorem motif_three (a : Fin 8) (r : Bool) :
    1 ≤ mark (motif a.val) r + mark (motif (a.val+18)) r +
      mark (motif (a.val+36)) r := by decide +revert

theorem motif_four (a : Fin 8) (r : Bool) :
    2 ≤ mark (motif a.val) r + mark (motif (a.val+18)) r +
      mark (motif (a.val+36)) r + mark (motif (a.val+54)) r := by decide +revert

theorem three (x : Train) (i : ℕ) (r : Bool) (h : segment x i 37) :
    1 ≤ mark (x i) r + mark (x (i+18)) r + mark (x (i+36)) r := by
  obtain ⟨a,ha⟩ := h
  have e := ha 0 (by decide)
  simp only [Nat.add_zero] at e
  rw [e, ha 18 (by decide), ha 36 (by decide)]
  exact motif_three a r

theorem four (x : Train) (i : ℕ) (r : Bool) (h : segment x i 55) :
    2 ≤ mark (x i) r + mark (x (i+18)) r + mark (x (i+36)) r +
      mark (x (i+54)) r := by
  obtain ⟨a,ha⟩ := h
  have e := ha 0 (by decide)
  simp only [Nat.add_zero] at e
  rw [e, ha 18 (by decide), ha 36 (by decide), ha 54 (by decide)]
  exact motif_four a r

theorem packed (s : ℕ → ℕ) (lo : 10 ≤ s 0) (hi : s 11 ≤ 109)
    (sep : ∀ j < 11, s j + 9 ≤ s (j+1)) (i : ℕ) (h : i ≤ 11) :
    s i = 10 + 9*i := by
  have mono : ∀ j ≤ 11, 10+9*j ≤ s j := by
    intro j hj
    induction j with
    | zero => exact lo
    | succ j ih => have := sep j (by omega); have := ih (by omega); omega
  have back : ∀ j ≤ 11, s (11-j) ≤ 10+9*(11-j) := by
    intro j hj
    induction j with
    | zero => exact hi
    | succ j ih =>
      have ht := sep (11-(j+1)) (by omega)
      rw [show 11-(j+1)+1 = 11-j by omega] at ht
      have := ih (by omega)
      omega
  have hb := back (11-i) (by omega)
  rw [show 11-(11-i) = i by omega] at hb
  exact le_antisymm hb (mono i h)

-- At full speed there are six releases of each sender parity.
-- Each receiver sign occurs at least twice within each parity.
theorem six (x : Train) (hx : admissible x) (i : ℕ) (hi : i ≤ 19) (r : Bool) :
    2 ≤ mark (x i) r + mark (x (i+18)) r + mark (x (i+36)) r +
      mark (x (i+54)) r + mark (x (i+72)) r + mark (x (i+90)) r := by
  obtain ⟨c,h⟩ := hx
  by_cases ha : i+55 ≤ c
  · have := four x i r (h _ _ (by omega) (.inl ha))
    omega
  by_cases hb : c ≤ i+36
  · have ht := four x (i+36) r (h _ _ (by omega) (.inr hb))
    simp only [Nat.add_assoc, Nat.reduceAdd] at ht
    omega
  have ht := three x (i+54) r (h _ _ (by omega) (.inr (by omega)))
  have := three x i r (h _ _ (by omega) (.inl (by omega)))
  simp only [Nat.add_assoc, Nat.reduceAdd] at ht
  omega

theorem motif_span (a : Fin 8) :
    motif a.val ≠ motif (a.val+12) ∧
    motif (a.val+10) ≠ motif (a.val+22) ∧
    (motif a.val ≠ motif (a.val+10) ∨ motif a.val ≠ motif (a.val+20)) := by
  decide +revert

theorem span (x : Train) (i j k : ℕ) (a : i+10 ≤ j) (b : j+10 ≤ k)
    (e : i%2 = j%2) (f : j%2 = k%2) (g : x i = x j) (l : x j = x k)
    (h : segment x i (k+1-i)) : i+24 ≤ k := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨h1,h2,h3⟩ := motif_span u
  have z := hu 0 (by omega)
  simp only [Nat.add_zero] at z
  by_contra bad
  have hj : j = i+10 ∨ j = i+12 := by omega
  have hk : k = i+20 ∨ k = i+22 := by omega
  rcases hj with rfl | rfl
  · rcases hk with rfl | rfl
    · rw [z, hu 10 (by omega)] at g
      rw [hu 10 (by omega), hu 20 (by omega)] at l
      exact h3.elim (fun t => t g) (fun t => t (g.trans l))
    · rw [hu 10 (by omega), hu 22 (by omega)] at l
      exact h2 l
  · rw [z, hu 12 (by omega)] at g
    exact h1 g

-- Four consecutive two-gap intervals. At most one crosses the change
-- of offset. Three need span 24, the fourth 20, then the final gap 10.
theorem ten_not_flat (x : Train) (hx : admissible x) (s : ℕ → ℕ)
    (lo : 10 ≤ s 0) (hi : s 9 ≤ 109) (sep : ∀ i < 9, s i + 9 ≤ s (i+1))
    (same : ∀ i < 9, s i % 2 = s (i+1) % 2)
    (flat : ∀ i < 9, x (s i) = x (s (i+1))) : False := by
  obtain ⟨c,h⟩ := hx
  have gap (i : ℕ) (hi : i < 9) : s i + 10 ≤ s (i+1) := by
    have := sep i hi
    have := same i hi
    omega
  have g0 := gap 0 (by decide)
  have g1 := gap 1 (by decide)
  have g2 := gap 2 (by decide)
  have g3 := gap 3 (by decide)
  have g4 := gap 4 (by decide)
  have g5 := gap 5 (by decide)
  have g6 := gap 6 (by decide)
  have g7 := gap 7 (by decide)
  have g8 := gap 8 (by decide)
  simp only [Nat.reduceAdd] at g0 g1 g2 g3 g4 g5 g6 g7 g8
  have bound (i : ℕ) (t : i < 8) (u : s (i+2) ≤ 109) :
      s i + 24 ≤ s (i+2) ∨ (s i < c ∧ c ≤ s (i+2)) := by
    by_cases e : s i < c ∧ c ≤ s (i+2)
    · exact .inr e
    have aa := gap i (by omega)
    have bb := gap (i+1) (by omega)
    change s (i+1) + 10 ≤ s (i+2) at bb
    exact .inl (span x (s i) (s (i+1)) (s (i+2)) aa bb
      (same i (by omega)) (same (i+1) (by omega))
      (flat i (by omega)) (flat (i+1) (by omega))
      (h (s i) (s (i+2)+1-s i) (by omega) (by omega)))
  have b0 := bound 0 (by decide) (by simp only [Nat.reduceAdd]; omega)
  have b2 := bound 2 (by decide) (by simp only [Nat.reduceAdd]; omega)
  have b4 := bound 4 (by decide) (by simp only [Nat.reduceAdd]; omega)
  have b6 := bound 6 (by decide) (by simp only [Nat.reduceAdd]; omega)
  simp only [Nat.reduceAdd] at b0 b2 b4 b6
  omega

-- Opposite corners of the two-bit square are the only lost pairings.
def clashes (a b c d : ℚ) := a*d+b*c

theorem edge_floor (a b c d k : ℚ)
    (ha : 2*k ≤ a) (hb : 2*k ≤ b) (hc : 2*k ≤ c) (hd : 2*k ≤ d) :
    2*k*(a+b+c+d)-8*k^2 ≤ clashes a b c d := by
  unfold clashes
  linarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hd),
    mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc)]

theorem loss_rate (n k H B : ℚ) (hk : 0 ≤ k) (hH : 1 ≤ H)
    (hkH : k ≤ H) (hsize : 12*k ≤ n) (hn : 1 < n)
    (hb : 2*k*n-8*k^2 ≤ B) :
    k*(16*H/(12*H-1)) ≤ B/(n-1) := by
  rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
  have h : 0 ≤ (8*H-2)*(n-12*k)+16*(H-k) :=
    add_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  linarith [mul_nonneg hk h, mul_le_mul_of_nonneg_right hb (show 0 ≤ 12*H-1 by linarith)]

theorem score_bound (n k H B ρ : ℚ) (hn : n ≤ 10*H+2*k) (hρ : 0 ≤ ρ)
    (hl : k*(16*H/(12*H-1)) ≤ B/(n-1)) :
    n/2-ρ*(B/(n-1)) ≤ 5*H + k*(1-ρ*(16*H/(12*H-1))) := by
  linarith [mul_le_mul_of_nonneg_left hl hρ]

theorem costly_speed (H k ρ : ℚ) (hH : 1 ≤ H) (hk : 0 < k)
    (hm : (12*H-1)/(16*H) < ρ) :
    5*H + k*(1-ρ*(16*H/(12*H-1))) < 5*H := by
  rw [div_lt_iff₀ (by linarith)] at hm
  have hs : 1 < ρ*(16*H/(12*H-1)) := by
    rw [← mul_div_assoc, lt_div_iff₀ (by linarith)]
    linarith
  linarith [mul_pos hk (sub_pos.mpr hs)]

theorem local_threshold :
    (12*(2:ℚ)-1)/(16*2) = 23/32 ∧
    12 - (23/32:ℚ)*(64/23) = 10 ∧
    12 - (1:ℚ)*(64/23) < 10 := by norm_num

abbrev Child := Bool × Bool
def fits (a b : Child) := a.1 = b.1 ∨ a.2 = b.2

-- false selects the sender bit, true the receiver bit.
def axis (a b : Child) : Child :=
  if a.1 = b.1 then (false, a.1) else (true, a.2)

def carries (z a : Child) := if z.1 then a.2 = z.2 else a.1 = z.2

theorem force_axis (a b c : Child) (h : a ≠ b) (e : fits a b)
    (f : fits a c) (g : fits b c) : carries (axis a b) c := by
  unfold fits at *
  unfold carries axis
  split <;> simp <;> grind

theorem transfer (a b c d : Child) (h : a ≠ b) (t : c ≠ d)
    (e : fits a b) (f : fits a c) (g : fits b c)
    (k : fits a d) (l : fits b d) : axis a b = axis c d := by
  have hc := force_axis a b c h e f g
  have hd := force_axis a b d h e k l
  unfold carries axis at *
  split_ifs at * <;> simp_all
  grind

-- Adjacent parents expose the SAME brood to every neighbour.
theorem common_axis {V : Type} (link : V → V → Prop)
    (conn : ∀ i j, Relation.ReflTransGen link i j) (root : V)
    (has : V → Child → Prop) (a b : V → Child)
    (ha : ∀ i, has i (a i)) (hb : ∀ i, has i (b i)) (diff : ∀ i, a i ≠ b i)
    (home : ∀ i x y, has i x → has i y → fits x y)
    (across : ∀ i j, link i j → ∀ x y, has i x → has j y → fits x y) :
    ∃ z, ∀ i x, has i x → carries z x := by
  have edge (i j : V) (e : link i j) : axis (a i) (b i) = axis (a j) (b j) := by
    apply transfer _ _ _ _ (diff i) (diff j) (home i _ _ (ha i) (hb i))
    · exact across i j e _ _ (ha i) (ha j)
    · exact across i j e _ _ (hb i) (ha j)
    · exact across i j e _ _ (ha i) (hb j)
    · exact across i j e _ _ (hb i) (hb j)
  have path (i j : V) (p : Relation.ReflTransGen link i j) :
      axis (a i) (b i) = axis (a j) (b j) := by
    induction p with
    | refl => rfl
    | tail _ h ih => exact ih.trans (edge _ _ h)
  refine ⟨axis (a root) (b root), ?_⟩
  intro i x hx
  rw [path _ _ (conn root i)]
  exact force_axis _ _ _ (diff i) (home i _ _ (ha i) (hb i))
    (home i _ _ (ha i) hx) (home i _ _ (hb i) hx)

-- A symmetric one-site proposal is accepted on candidate receipts alone.
-- a and b are the old and new local factors, u the unaffected product.
theorem local_balance (a b u q : ℚ) (m : ℕ) :
    (u * a)^m * (q * b^m) = (u * b)^m * (q * a^m) := by
  simp only [mul_pow]
  ring

-- Full rematching on a two-parent edge. A losing edge falls short
-- by at least 1/19 paid pairs, even when only one mismatch is possible.
theorem deficit (n B k : ℚ) (hn : 1 < n)
    (fast : 1 ≤ k ∧ n/2 - B/(n-1) ≤ 10 + k*(1-32/23) ∨
      n ≤ 18 ∧ 0 ≤ B ∨ n = 20 ∧ 1 ≤ B) :
    (1+(n/2 - B/(n-1)))/11 ≤ 208/209 := by
  rcases fast with ⟨hk,h⟩ | ⟨hl,hb⟩ | ⟨he,hb⟩
  · linarith
  · have hd := div_nonneg hb (sub_nonneg.mpr hn.le)
    linarith
  · subst n
    linarith

theorem weight_ratio (S : Type) [Fintype S] (w : S → ℚ) (M : ℕ) (u : ℚ)
    (err : S → Prop) [DecidablePred err]
    (h : ∀ s, err s → w s ≤ u*(208/209)^M) (hu : 0 ≤ u) :
    (∑ s, if err s then w s else 0) ≤ Fintype.card S * (u*(208/209)^M) := by
  calc
    _ ≤ ∑ _s : S, u*(208/209)^M := by
      apply Finset.sum_le_sum
      intro s _
      split
      · exact h s ‹_›
      · positivity
    _ = _ := by simp

-- Fixed point evaluation of a convex combination. Here e is the
-- inherited uniform error and δ the total downward rounding of weights.
theorem rounded_average {S : Type} [Fintype S] (p q v w : S → ℚ)
    (e δ : ℚ) (hp : ∀ i, 0 ≤ p i)
    (hcomp : ∀ i, q i ≤ p i) (hu : ∑ i, p i = 1)
    (hd : ∑ i, (p i - q i) ≤ δ) (hw : ∀ i, w i ∈ Set.Icc (0:ℚ) 1)
    (hl : ∀ i, w i ≤ v i) (hh : ∀ i, v i ≤ w i + e) :
    (∑ i, q i * w i) ≤ ∑ i, p i * v i ∧
    (∑ i, p i * v i) ≤ (∑ i, q i * w i) + e + δ := by
  constructor
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul (hcomp i) (hl i) (hw i).1 (hp i)
  · have bound (i : S) : p i*v i ≤ q i*w i + p i*e + (p i-q i) := by
      linarith [mul_le_mul_of_nonneg_left (hh i) (hp i),
        mul_nonneg (sub_nonneg.mpr (hcomp i)) (sub_nonneg.mpr (hw i).2)]
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => bound i
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hu, one_mul] at h
    linarith

theorem final_interval (p : ℚ)
    (lo : (9625064902984653:ℚ)/10^16 - 512/2^64 ≤ p)
    (hi : p ≤ (9628859051641796:ℚ)/10^16 + 512/2^64) :
    9625/10000 < p ∧ p < 9629/10000 := by
  constructor <;> linarith

end KitRematch
