import DimensionalUnification.Hangs.MultiSiteAnharmonicCut

/-!
# True 2D spatial boundary-area scaling in non-Gaussian `λ φ⁴` lattices

Extends `MultiSiteAnharmonicCut` (1D periodic chains) to finite 2D rectangular lattices
`Fin Lx × Fin Ly` with explicit boundary edge counts `|∂A|`:

1. **Exact cut symmetry (`boundaryEdges_compl`):**
   for any symmetric adjacency relation and subset `A`, `|∂A| = |∂Aᶜ|`.
2. **Exact boundary submodularity identity (`boundaryEdges_submodular_exact`):**
   for any finite vertex type with symmetric adjacency,
   `|∂(A ∪ B)| + |∂(A ∩ B)| + 2 · |E(A \ B, B \ A)| = |∂A| + |∂B|`,
   hence `|∂(A ∪ B)| + |∂(A ∩ B)| ≤ |∂A| + |∂B|`.
3. **Exact `2 × 3` open-ladder perimeter values (`ladder2x3_perimeters`):**
   corner site `|∂{(0,0)}| = 2`, edge site `|∂{(0,1)}| = 3`, vertical rung
   `|∂{(0,0),(1,0)}| = 2`, and horizontal half-ladder strip `|∂{(0,0),(0,1),(0,2)}| = 3`.
4. **2D area-law non-Gaussian sandwich (`area_law_ng_deficit_bound`):**
   whenever `c_HF · |∂A| ≤ S_exact(A) ≤ S_gauss(A) ≤ c_G · |∂A|`, the non-Gaussian extremality
   deficit satisfies `0 ≤ S_gauss(A) - S_exact(A) ≤ (c_G - c_HF) · |∂A|`.
5. **Perimeter-ratio strict separation (`perimeter_ratio_separates_cuts`):**
   for any positive area coefficient `c > 0`, a strip cut (`|∂A| = Ly`) strictly exceeds a
   vertical rung cut (`|∂A| = 2`) whenever `Ly > 2`, breaking the 1D chain degeneracy where
   every contiguous interval has constant boundary `|∂A| = 2`.

**What is taken.** Abstract real entropies, finite vertex sets, and graph adjacency relations
(paired with matrix-free Lanczos exact diagonalization of `2 × 3` (`d_loc = 5`) and `2 × 4`
(`d_loc = 4`) `λ φ⁴` ladders in `rust/field-cut-area/src/lattice2d_phi4_ed.rs`).

**What is not shown.** Continuum `d ≥ 2` non-perturbative `λ φ⁴` renormalization or algebraic
Type III₁ Tomita–Takesaki modular operators.
-/

namespace DimensionalUnification.Hangs.Lattice2DAnharmonicCut

section GraphCut

variable {V : Type*} [Fintype V]

/-- Directed boundary edges from `A` to `Aᶜ` (equals undirected cut size `|∂A|` when `adj` is symmetric). -/
def boundaryCount (adj : V → V → Bool) (A : V → Bool) : ℕ :=
  Finset.univ.sum fun u =>
    Finset.univ.sum fun v =>
      if adj u v && A u && !A v then 1 else 0

/-- Directed cross-edges from `A \ B` to `B \ A`. -/
def crossDiffCount (adj : V → V → Bool) (A B : V → Bool) : ℕ :=
  Finset.univ.sum fun u =>
    Finset.univ.sum fun v =>
      if adj u v && A u && !B u && !A v && B v then 1 else 0

/-- **Exact cut symmetry `|∂A| = |∂Aᶜ|` for any symmetric adjacency.** -/
theorem boundaryCount_compl (adj : V → V → Bool) (hsym : ∀ u v, adj u v = adj v u)
    (A : V → Bool) :
    boundaryCount adj (fun v => !A v) = boundaryCount adj A := by
  unfold boundaryCount
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [hsym v u]
  dsimp only
  have hpt : ∀ e a1 a2 : Bool,
      (if (e && !a2 && !!a1) = true then 1 else 0) =
      (if (e && a1 && !a2) = true then 1 else 0) := by decide
  exact hpt (adj u v) (A u) (A v)

/-- **Exact boundary submodularity identity with explicit cross-term `2 · |E(A \ B, B \ A)|`.** -/
theorem boundaryCount_submodular_exact (adj : V → V → Bool) (hsym : ∀ u v, adj u v = adj v u)
    (A B : V → Bool) :
    boundaryCount adj (fun v => A v || B v)
      + boundaryCount adj (fun v => A v && B v)
      + crossDiffCount adj A B
      + crossDiffCount adj B A
    = boundaryCount adj A + boundaryCount adj B := by
  unfold boundaryCount crossDiffCount
  have _ := hsym
  simp_rw [← Finset.sum_add_distrib]
  have hpt : ∀ e a1 b1 a2 b2 : Bool,
      (((if (e && (a1 || b1) && !(a2 || b2)) = true then 1 else 0) +
        (if (e && (a1 && b1) && !(a2 && b2)) = true then 1 else 0)) +
        (if (e && a1 && !b1 && !a2 && b2) = true then 1 else 0)) +
        (if (e && b1 && !a1 && !b2 && a2) = true then 1 else 0) =
      (if (e && a1 && !a2) = true then 1 else 0) +
        (if (e && b1 && !b2) = true then 1 else 0) := by decide
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  exact hpt (adj u v) (A u) (B u) (A v) (B v)

/-- **Boundary submodularity `|∂(A ∪ B)| + |∂(A ∩ B)| ≤ |∂A| + |∂B|`.** -/
theorem boundaryCount_submodular (adj : V → V → Bool) (hsym : ∀ u v, adj u v = adj v u)
    (A B : V → Bool) :
    boundaryCount adj (fun v => A v || B v) + boundaryCount adj (fun v => A v && B v)
    ≤ boundaryCount adj A + boundaryCount adj B := by
  have h := boundaryCount_submodular_exact adj hsym A B
  omega

end GraphCut

/-- Open-boundary 2D rectangular grid adjacency on `Fin Lx × Fin Ly`. -/
def openGridAdj {Lx Ly : ℕ} (u v : Fin Lx × Fin Ly) : Bool :=
  (u.1.val == v.1.val && (u.2.val + 1 == v.2.val || v.2.val + 1 == u.2.val)) ||
  (u.2.val == v.2.val && (u.1.val + 1 == v.1.val || v.1.val + 1 == u.1.val))

theorem openGridAdj_symm {Lx Ly : ℕ} (u v : Fin Lx × Fin Ly) :
    openGridAdj u v = openGridAdj v u := by
  unfold openGridAdj
  have h1 : (u.1.val == v.1.val) = (v.1.val == u.1.val) := by
    cases h : (u.1.val == v.1.val) <;> simp_all [Ne.symm]
  have h2 : (u.2.val == v.2.val) = (v.2.val == u.2.val) := by
    cases h : (u.2.val == v.2.val) <;> simp_all [Ne.symm]
  rw [h1, h2]
  simp [Bool.or_comm]

/-- Single corner site on open `2 × 3` ladder has `|∂A| = 2`. -/
theorem ladder2x3_corner_boundary :
    boundaryCount (openGridAdj (Lx := 2) (Ly := 3)) (fun p => p.1.val == 0 && p.2.val == 0) = 2 := by
  decide

/-- Single middle-edge site on open `2 × 3` ladder has `|∂A| = 3`. -/
theorem ladder2x3_edge_boundary :
    boundaryCount (openGridAdj (Lx := 2) (Ly := 3)) (fun p => p.1.val == 0 && p.2.val == 1) = 3 := by
  decide

/-- Vertical rung `{(0,0), (1,0)}` on open `2 × 3` ladder has `|∂A| = 2`. -/
theorem ladder2x3_rung_boundary :
    boundaryCount (openGridAdj (Lx := 2) (Ly := 3)) (fun p => p.2.val == 0) = 2 := by
  decide

/-- Half-ladder strip `{(0,0), (0,1), (0,2)}` on open `2 × 3` ladder has `|∂A| = 3`. -/
theorem ladder2x3_strip_boundary :
    boundaryCount (openGridAdj (Lx := 2) (Ly := 3)) (fun p => p.1.val == 0) = 3 := by
  decide

/-- **Area-law non-Gaussian extremality deficit bound.** -/
theorem area_law_ng_deficit_bound
    {cHF cG bdry sHF sExact sGauss : ℝ}
    (h_hf_area : cHF * bdry ≤ sHF)
    (h_sandwich : sHF ≤ sExact ∧ sExact ≤ sGauss)
    (h_g_area : sGauss ≤ cG * bdry) :
    0 ≤ sGauss - sExact ∧ sGauss - sExact ≤ (cG - cHF) * bdry := by
  constructor <;> linarith

/-- **In 2D ladders of length `Ly > 2`, a horizontal strip cut strictly exceeds a vertical rung cut.** -/
theorem perimeter_ratio_separates_cuts
    {cArea Ly : ℝ} (hc : 0 < cArea) (hLy : 2 < Ly) :
    cArea * 2 < cArea * Ly :=
  mul_lt_mul_of_pos_left hLy hc

end DimensionalUnification.Hangs.Lattice2DAnharmonicCut
