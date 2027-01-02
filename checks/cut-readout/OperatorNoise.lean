import OperatorUpkeep

noncomputable section
namespace OperatorNoise
open OperatorUpkeep

/-- With A and B fair independent bits, q a b is Pr(C=1 | A=a,B=b).
    Each of the other two pairs must also be fair independent. -/
def fairPairs (q : Bool → Bool → ℝ) :=
  (∀ i, q i false + q i true = 1) ∧ (∀ j, q false j + q true j = 1)

theorem parityLaw (q : Bool → Bool → ℝ) (h : fairPairs q) (a b : Bool) :
    q a b = if a = b then q false false else 1 - q false false := by
  have e := h.1 false
  have f := h.2 false
  have g := h.1 true
  cases a <;> cases b <;> simp <;> linarith

def pack (x : Bool × Bool × Bool) :=
  (x.1, x.2.1, (x.1 ^^ x.2.1) ^^ x.2.2)

theorem reversible : ∀ x, pack (pack x) = x := by decide

theorem residual (a b error : Bool) :
    pack (a,b,(a ^^ b) ^^ error) = (a,b,error) := by
  cases a <;> cases b <;> cases error <;> decide

def binary (t : ℝ) := -(t * Real.log t + (1-t) * Real.log (1-t)) / Real.log 2

theorem symmetric (t : ℝ) : binary (1-t) = binary t := by
  unfold binary
  rw [sub_sub_cancel,add_comm]

theorem conditional (q : Bool → Bool → ℝ) (h : fairPairs q) (a b : Bool) :
    binary (q a b) = binary (q false false) := by
  rw [parityLaw q h a b]
  split <;> simp [symmetric]

theorem minimum (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    0 ≤ binary t ∧ (binary t = 0 ↔ t = 0 ∨ t = 1) := by
  rcases lo.eq_or_lt with e|l
  · subst t; norm_num [binary]
  rcases hi.eq_or_lt with e|u
  · subst t; norm_num [binary]
  have a := mul_neg_of_pos_of_neg l (Real.log_neg l u)
  have b := mul_neg_of_pos_of_neg (sub_pos.mpr u)
    (Real.log_neg (sub_pos.mpr u) (by linarith))
  have p : 0 < binary t :=
    div_pos (by linarith) (Real.log_pos (by norm_num))
  exact ⟨p.le, iff_of_false p.ne' (by grind)⟩

theorem independent : binary (1/2) = 1 := by
  unfold binary
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num,Real.log_div (by norm_num) (by norm_num), Real.log_one]
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  field_simp
  ring

/-- Total group reset cost c times H joint bits, with no per-member penalty. -/
def growthCap (k : ℕ) (c H : ℝ) :=
  max 0 ((k:ℝ)*(k+1) - c*H) * retain k

theorem bound {k : ℕ} (hk : 0 < k) (c H f : ℝ) (p : Fin k → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hf : f ≤ (k:ℝ)*(k+1)) :
    max 0 (f-c*H) * (k.factorial * ∏ i, p i) ≤ growthCap k c H := by
  unfold growthCap retain
  exact mul_le_mul (max_le_max le_rfl (by linarith))
    (mul_le_mul_of_nonneg_left (retention hk p hp hs) (by positivity))
    (mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ => hp i))) (by positivity)

theorem baseline (k : ℕ) (c : ℝ) : growthCap k c k = ceiling k c := by
  unfold growthCap ceiling
  rw [mul_sub,mul_comm c]

theorem pair (c : ℝ) (hi : c < 1) : growthCap 2 c 2 = 3-c := by
  norm_num [growthCap,retain,Nat.factorial]
  rw [max_eq_right (by linarith)]
  ring

theorem switch (c h : ℝ) (hi : c < 1) :
    growthCap 2 c 2 < growthCap 3 c (2+h) ↔ 3 < c*(5-2*h) := by
  rw [pair c hi]
  norm_num [growthCap,retain,Nat.factorial]
  rw [max_def]
  split <;> constructor <;> intro <;> nlinarith

theorem large (k : ℕ) (hk : 4 ≤ k) (c H : ℝ) (lo : 0 ≤ c)
    (hi : c < 1) (pos : 0 ≤ H) : growthCap k c H < growthCap 2 c 2 := by
  rw [pair c hi]
  have e : growthCap k c H ≤ ceiling k 0 := by
    unfold growthCap ceiling
    apply mul_le_mul_of_nonneg_right _ (by unfold retain; positivity)
    apply max_le_max le_rfl
    nlinarith
  apply lt_of_le_of_lt (e.trans (tailBound 4 k 0 (by decide) (by norm_num) hk))
  norm_num [ceiling,retain,Nat.factorial]
  linarith

theorem best (k : ℕ) (hk : 0 < k) (ne : k ≠ 3) (c H : ℝ) (lo : 3/5 < c)
    (hi : c < 1) (pos : 0 ≤ H) (fair : k = 2 → H = 2) :
    growthCap k c H < growthCap 3 c 2 := by
  have e : growthCap 2 c 2 < growthCap 3 c 2 := by
    simpa using (switch c 0 hi).mpr (by linarith)
  by_cases h : 4 ≤ k
  · exact (large k h c H (by linarith) hi pos).trans e
  have : k = 1 ∨ k = 2 := by omega
  rcases this with rfl|rfl
  · apply lt_trans _ e
    rw [pair c hi]
    norm_num [growthCap,retain,Nat.factorial]
    have := mul_nonneg (show 0 ≤ c by linarith) pos
    constructor <;> linarith
  · rwa [fair rfl]

theorem onlyParity (c t : ℝ) (lo : 0 < c) (hi : c < 1)
    (l : 0 ≤ t) (u : t ≤ 1) :
    growthCap 3 c (2+binary t) = growthCap 3 c 2 ↔ t = 0 ∨ t = 1 := by
  rw [← (minimum t l u).2]
  constructor
  · intro h
    norm_num [growthCap,retain,Nat.factorial] at h
    rw [max_def,max_def] at h
    have := (minimum t l u).1
    apply (mul_eq_zero.mp (show c * binary t = 0 by split_ifs at h <;> nlinarith)).resolve_left lo.ne'
  · intro e
    rw [e,add_zero]

/-- Extra reset/compression work is charged to the triple in site units. -/
theorem friction (c h w : ℝ) (hi : c < 1) :
    growthCap 2 c 2 < max 0 (12-c*(2+h)-w) * retain 3 ↔
      3 + 2*w < c*(5-2*h) := by
  rw [pair c hi]
  norm_num [retain,Nat.factorial]
  rw [max_def]
  split <;> constructor <;> intro <;> nlinarith

theorem control (k : ℕ) (hk : 0 < k) (ne : k ≠ 2) (c : ℝ) (hi : c < 1) :
    growthCap k c k < growthCap 2 c 2 := by
  rw [baseline,show growthCap 2 c 2 = ceiling 2 c by simpa using baseline 2 c]
  exact two k c hi hk ne

/- Each link reads the XOR of two site bits. Adding link signals cancels
    repeated endpoints. This is the support of the sum over the binary field. -/
variable {V : Type} [DecidableEq V]
def delta (A B : Finset V) := (A \ B) ∪ (B \ A)

theorem linkSupport (A B : Finset V) (v : V) :
    decide (v ∈ delta A B) = (decide (v ∈ A) ^^ decide (v ∈ B)) := by
  by_cases a : v ∈ A <;> by_cases b : v ∈ B <;> simp [delta,a,b]

theorem triangle (A B : Finset V) (a : A.card = 2) (b : B.card = 2)
    (c : (delta A B).card = 2) :
    ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      A = {x,y} ∧ B = {x,z} ∧ delta A B = {y,z} := by
  have d : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    simp
    tauto
  unfold delta at c
  rw [Finset.card_union_of_disjoint d] at c
  have ha := Finset.card_sdiff_add_card_inter A B
  have hb := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at hb
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (show (A ∩ B).card = 1 by omega)
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp (show (A \ B).card = 1 by omega)
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp (show (B \ A).card = 1 by omega)
  have ex : x ∈ A ∧ x ∈ B := Finset.mem_inter.mp (by rw [hx]; simp)
  have ey : y ∈ A ∧ y ∉ B := Finset.mem_sdiff.mp (by rw [hy]; simp)
  have ez : z ∈ B ∧ z ∉ A := Finset.mem_sdiff.mp (by rw [hz]; simp)
  refine ⟨x,y,z,by grind,by grind,by grind,?_,?_,?_⟩
  · ext v
    have q : v ∈ A ∩ B ↔ v = x := by rw [hx]; simp
    have r : v ∈ A \ B ↔ v = y := by rw [hy]; simp
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton] at *
    tauto
  · ext v
    have q : v ∈ A ∩ B ↔ v = x := by rw [hx]; simp
    have r : v ∈ B \ A ↔ v = z := by rw [hz]; simp
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton] at *
    tauto
  · simp [delta,hy,hz]

theorem closedLoop (x y z : Bool) :
    ((x ^^ y) ^^ (x ^^ z)) = (y ^^ z) := by
  cases x <;> cases y <;> cases z <;> decide

theorem priceExample :
    growthCap 2 (4/5) 2 = 11/5 ∧ growthCap 3 (4/5) 3 = 32/15 ∧
    growthCap 3 (4/5) 2 = 104/45 := by
  norm_num [growthCap,retain,Nat.factorial]

theorem cheap (c : ℝ) (lo : 0 ≤ c) (hi : c < 3/5) (h : ℝ) (pos : 0 ≤ h) :
    growthCap 3 c (2+h) < growthCap 2 c 2 := by
  rw [pair c (by linarith)]
  norm_num [growthCap,retain,Nat.factorial]
  rw [max_def]
  split <;> nlinarith

theorem jointWinner (k : ℕ) (hk : 0 < k) (ne : k ≠ 3) (c H : ℝ) (lo : 3/5 < c)
    (hi : c < 1) (pos : 0 ≤ H) (fair : k = 2 → H = 2)
    (f : ℝ) (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hf : f ≤ (k:ℝ)*(k+1)) (y : Site) :
    max 0 (f-c*H) * (k.factorial * ∏ i, p i) <
      max 0 ((fresh move y : ℝ)-c*2) * ((Nat.factorial 3 : ℝ) *
        ∏ _i : Fin 3, (1/3:ℝ)) := by
  apply lt_of_le_of_lt (bound hk c H f p hp hs hf)
  have e := best k hk ne c H lo hi pos fair
  rw [witness]
  norm_num [growthCap,retain,Nat.factorial] at e ⊢
  exact e

end OperatorNoise
