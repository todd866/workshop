import CutPrice

noncomputable section
namespace CutState
open Unification.EntanglementSharedStructure Unification.MeasurementAsErasure
open Unification.Rivals.EntanglementSpacetime Unification.WholeHyperbolic
open CutPrice Matrix

abbrev Bit := Fin 2
abbrev Pair := Bit × Bit
abbrev Wave := Pair → Bit → Bit → ℂ

def psi : Wave := fun a b c => if a = (b,c) then 1/2 else 0
def left : Matrix Pair Pair ℂ := fun a p => psi a p.1 p.2
def mid : Matrix Bit (Pair × Bit) ℂ := fun b p => psi p.1 b p.2
def right : Matrix Bit (Pair × Bit) ℂ := fun c p => psi p.1 p.2 c

theorem gramA : left * leftᴴ = diagonal (fun _ => ((1/4 : ℝ) : ℂ)) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [show starRingEnd ℂ 2 = 2 by rw [map_ofNat], Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two, diagonal_apply, left, psi]

theorem gramB : mid * midᴴ = diagonal (fun _ => ((1/2 : ℝ) : ℂ)) := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [show starRingEnd ℂ 2 = 2 by rw [map_ofNat], Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two, diagonal_apply, mid, psi]

theorem gramC : right * rightᴴ = diagonal (fun _ => ((1/2 : ℝ) : ℂ)) := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [show starRingEnd ℂ 2 = 2 by rw [map_ofNat], Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two, diagonal_apply, right, psi]

theorem pureA : IsPureState left := by
  rw [IsPureState, gramA]
  norm_num [trace, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem pureB : IsPureState mid := by
  rw [IsPureState, gramB]
  norm_num [trace, Fin.sum_univ_two]

theorem pureC : IsPureState right := by
  rw [IsPureState, gramC]
  norm_num [trace, Fin.sum_univ_two]

theorem entropyA : vonNeumannEntropy (reducedLeft left pureA) = 2 * Real.log 2 := by
  rw [vonNeumannEntropy_diagonal _ (fun _ => 1/4) gramA]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Real.negMulLog_def, one_div,
    Real.log_inv]
  rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
  norm_num
  ring

theorem entropyB : vonNeumannEntropy (reducedLeft mid pureB) = Real.log 2 := by
  rw [vonNeumannEntropy_diagonal _ (fun _ => 1/2) gramB]
  simp only [Fin.sum_univ_two, Real.negMulLog_def, one_div, Real.log_inv]
  ring

theorem entropyC : vonNeumannEntropy (reducedLeft right pureC) = Real.log 2 := by
  rw [vonNeumannEntropy_diagonal _ (fun _ => 1/2) gramC]
  simp only [Fin.sum_univ_two, Real.negMulLog_def, one_div, Real.log_inv]
  ring

theorem singleton (a : ℝ) (ha : 0 < a) (h : 2 ≤ a) :
    cut (star a ha) {0} = 2 ∧ cut (star a ha) {1} = 1 ∧ cut (star a ha) {2} = 1 := by
  rw [same a ha h]
  have bound : ∀ i : Fin 3, 2 * (star 2 (by norm_num)).arm i ≤
      (star 2 (by norm_num)).totalWeight := by
    intro i
    fin_cases i <;> norm_num [CutPrice.star, mkTripodStar, WeightedStar.totalWeight,
      Fin.sum_univ_succ, Matrix.cons_val]
  rw [recover _ 0 (bound 0), recover _ 1 (bound 1), recover _ 2 (bound 2)]
  exact ⟨rfl,rfl,rfl⟩

def realizes (w : Wave) (S : WeightedStar 3) : Prop :=
  ∃ (hA : IsPureState (fun a (p : Pair) => w a p.1 p.2))
    (hB : IsPureState (fun b (p : Pair × Bit) => w p.1 b p.2))
    (hC : IsPureState (fun c (p : Pair × Bit) => w p.1 p.2 c)),
    vonNeumannEntropy (reducedLeft _ hA) = cut S {0} * Real.log 2 ∧
    vonNeumannEntropy (reducedLeft _ hB) = cut S {1} * Real.log 2 ∧
    vonNeumannEntropy (reducedLeft _ hC) = cut S {2} * Real.log 2

theorem common (a : ℝ) (ha : 0 < a) (h : 2 ≤ a) : realizes psi (star a ha) := by
  obtain ⟨h0,h1,h2⟩ := singleton a ha h
  refine ⟨pureA,pureB,pureC,?_⟩
  rw [h0,h1,h2,one_mul]
  exact ⟨entropyA,entropyB,entropyC⟩

theorem noDecoder : ¬ ∃ f : Wave → ℝ, ∀ w S, realizes w S → f w = price S := by
  rintro ⟨f,h⟩
  have h2 := h psi _ (common 2 (by norm_num) le_rfl)
  have h3 := h psi _ (common 3 (by norm_num) (by norm_num))
  rw [values.2.1] at h2
  rw [values.2.2] at h3
  linarith

def model {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (M : Matrix A B ℂ) (p : IsPureState M) (G h : ℝ) (hg : 0 < G) (hh : 0 < h)
    (areaUnits : ℝ) (e : vonNeumannEntropy (reducedLeft M p) = areaUnits * Real.log 2) :
    HolographicBipartiteModel A B where
  G_N := G
  hG := hg
  ħ := h
  hħ := hh
  M := M
  hPure := p
  bulkArea := 4 * G * h * (areaUnits * Real.log 2)
  rt_law := by rw [e]; field_simp

theorem tightUnique (w : Wave) (S T : WeightedStar 3)
    (hs : realizes w S) (ht : realizes w T)
    (bs : ∀ i, 2 * S.arm i ≤ S.totalWeight)
    (bt : ∀ i, 2 * T.arm i ≤ T.totalWeight) :
    S = T := by
  obtain ⟨_,_,_,s0,s1,s2⟩ := hs
  obtain ⟨_,_,_,t0,t1,t2⟩ := ht
  have sameCut : ∀ i : Fin 3, cut S {i} = cut T {i} := by
    intro i
    apply mul_right_cancel₀ (Real.log_pos (show (1:ℝ) < 2 by norm_num)).ne'
    fin_cases i
    · exact s0.symm.trans t0
    · exact s1.symm.trans t1
    · exact s2.symm.trans t2
  have he : S.arm = T.arm := by
    funext i
    rw [← recover S i (bs i), ← recover T i (bt i), sameCut]
  cases S
  cases T
  congr

def trim (S : WeightedStar 3) : WeightedStar 3 where
  arm i := min (S.arm i) (S.totalWeight - S.arm i)
  harm_pos i := by
    have p := S.harm_pos 0
    have q := S.harm_pos 1
    have r := S.harm_pos 2
    apply lt_min (S.harm_pos i)
    rw [WeightedStar.totalWeight, Fin.sum_univ_three]
    fin_cases i <;> norm_num <;> linarith

theorem trimArm (S : WeightedStar 3) (i : Fin 3) : (trim S).arm i = cut S {i} := by
  rw [cut, WeightedStar.bipartition_minCut_eq, Finset.sum_singleton]
  have h := Finset.sum_add_sum_compl ({i} : Finset (Fin 3)) S.arm
  rw [Finset.sum_singleton] at h
  simp only [trim, WeightedStar.totalWeight, ← h, add_sub_cancel_left]

theorem tight (S : WeightedStar 3) (i : Fin 3) :
    2 * (trim S).arm i ≤ (trim S).totalWeight := by
  have p := S.harm_pos 0
  have q := S.harm_pos 1
  have r := S.harm_pos 2
  simp only [trim, WeightedStar.totalWeight, Fin.sum_univ_three]
  fin_cases i <;> norm_num <;> simp only [min_def] <;> split_ifs <;> linarith

theorem preserves (w : Wave) (S : WeightedStar 3) (hs : realizes w S) :
    realizes w (trim S) := by
  obtain ⟨a,b,c,h⟩ := hs
  refine ⟨a,b,c,?_⟩
  rw [recover _ 0 (tight S 0), recover _ 1 (tight S 1), recover _ 2 (tight S 2),
    trimArm, trimArm, trimArm]
  exact h

theorem optimal (w : Wave) (S T : WeightedStar 3) (hs : realizes w S) (ht : realizes w T) :
    trim S = T ∨ (trim S).totalWeight < T.totalWeight := by
  have he := tightUnique w _ _ (preserves w S hs) (preserves w T ht) (tight S) (tight T)
  rw [he]
  by_cases h : ∀ i, 2 * T.arm i ≤ T.totalWeight
  · exact Or.inl (tightUnique w _ _ (preserves w T ht) ht (tight T) h)
  · push Not at h
    obtain ⟨i,hi⟩ := h
    right
    apply Finset.sum_lt_sum (fun j _ => min_le_left (T.arm j) (T.totalWeight - T.arm j))
    exact ⟨i, Finset.mem_univ _, lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩

def index (S : WeightedStar 3) := S.totalWeight * (∑ i, (S.arm i)⁻¹)

theorem indexPrice (S : WeightedStar 3) :
    0 < index S - 1 ∧ price S = 2 + 2 / (index S - 1) := by
  have hp := (S.harmonicRate_bounds (by decide)).2.2.1
  have hi : 0 < ∑ i, (S.arm i)⁻¹ :=
    Finset.sum_pos (fun i _ => inv_pos.mpr (S.harm_pos i)) Finset.univ_nonempty
  unfold WeightedStar.harmonicRate WeightedStar.effResistance at hp
  have he : 0 < index S - 1 := by
    rw [index, sub_pos, ← div_lt_iff₀ hi, one_div]
    linarith
  refine ⟨he, ?_⟩
  rw [price, WeightedStar.cyclePerimeter, WeightedStar.harmonicRate,
    WeightedStar.effResistance, div_eq_iff hp.ne']
  field_simp
  unfold index
  simp only [one_div]
  linear_combination S.totalWeight * mul_inv_cancel₀ hi.ne'

theorem better (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : b+c < a) :
    price (mkTripodStar a b c ha hb hc) <
      price (mkTripodStar (b+c) b c (by positivity) hb hc) := by
  obtain ⟨_,e⟩ := indexPrice (mkTripodStar a b c ha hb hc)
  obtain ⟨hp,f⟩ := indexPrice (mkTripodStar (b+c) b c (by positivity) hb hc)
  rw [e,f]
  apply add_lt_add_right
  apply div_lt_div_of_pos_left (by norm_num) hp
  apply sub_lt_sub_right
  norm_num [index, WeightedStar.totalWeight, Fin.sum_univ_three, mkTripodStar, Matrix.cons_val]
  have lt : a⁻¹ < b⁻¹ := by
    simpa only [one_div] using one_div_lt_one_div_of_lt hb (show b < a by linarith)
  have diff : 0 < (a-(b+c))*(b⁻¹+c⁻¹-a⁻¹) :=
    mul_pos (by linarith) (by linarith [inv_pos.mpr hc])
  have hs : 0 < b+c := by positivity
  have hz := mul_inv_cancel₀ hs.ne'
  have hy := mul_inv_cancel₀ ha.ne'
  linarith only [diff,hz,hy]

end CutState
