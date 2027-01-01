import Mathlib

/-! RaySpectrum. Scalar mechanics, the full-coverage equivalence and two finite
witnesses. The drive, sampling law and conversion of a spring load into a
successful phase transfer are specified in CLOCK_RAY_SPECTRUM.md. -/
namespace RaySpectrum

-- An equal shift on the four shafts at one index is invisible to both circuits.
theorem neutral (p q u v a : ℝ) :
    (p+a)-(q+a) = p-q ∧ (u+a)-(v+a) = u-v ∧
    (p+a)+(q+a)-(u+a)-(v+a) = p+q-u-v := by
  constructor
  · ring
  constructor <;> ring

-- Each arm can draw the cosine quadrature, leaving the sine unused.
theorem quadrature (x : ℝ) : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq x

theorem mixer (a b c d : ℝ) :
    (a+2*b+4*c+8*d)^2 ≤ 85*(a^2+b^2+c^2+d^2) := by
  nlinarith [sq_nonneg (2*a-b), sq_nonneg (4*a-c), sq_nonneg (8*a-d),
    sq_nonneg (4*b-2*c), sq_nonneg (8*b-2*d), sq_nonneg (8*c-4*d)]

theorem mixer_error (a b c d : ℝ)
    (ha : |a| ≤ 1/32) (hb : |b| ≤ 1/32) (hc : |c| ≤ 1/32) (hd : |d| ≤ 1/32) :
    |a+2*b+4*c+8*d| ≤ 15/32 := by
  rw [abs_le] at *
  constructor <;> linarith

theorem spring (x y c s : ℝ) (h : c^2+s^2 = 1) :
    ((x+y)/2+(x-y)*c/2)^2/2 + ((x+y)/2-(x-y)*c/2)^2/2 +
    (x-y)^2*s^2/4 = (x^2+y^2)/2 := by
  linear_combination ((x-y)^2/4) * h

def pays (x y : ℝ) : Prop := 270336*(x-y)^2/4 ≥ 67584

theorem threshold (x y : ℝ) : pays x y ↔ 1 ≤ |x-y| := by
  unfold pays
  have hs := sq_abs (x-y)
  constructor
  · intro h
    by_contra! hlt
    nlinarith [abs_nonneg (x-y)]
  · intro h
    nlinarith

theorem separates {x y : ℝ} {i j : ℕ}
    (hx : |x - (2*(i:ℝ)-15)| ≤ 15/32)
    (hy : |y - (2*(j:ℝ)-15)| ≤ 15/32) :
    pays x y ↔ i ≠ j := by
  rw [threshold, le_abs]
  rw [abs_le] at hx hy
  constructor
  · intro h he
    subst j
    rcases h with h|h <;> linarith
  · intro h
    rcases lt_or_gt_of_ne h with h|h
    · have hs : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast h
      right
      linarith
    · have hs : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast h
      left
      linarith

theorem full_coverage {n : ℕ} (word : Fin n → Fin n) (v : Fin n → ℝ)
    (err : ∀ i, |v i - (2*((word i).val:ℝ)-15)| ≤ 15/32) :
    (∀ i j, i ≠ j → pays (v i) (v j)) ↔ Function.Bijective word := by
  rw [Finite.injective_iff_bijective.symm]
  constructor
  · intro h i j he
    by_contra hne
    exact (separates (err i) (err j)).mp (h i j hne) (congrArg Fin.val he)
  · intro h i j hne
    exact (separates (err i) (err j)).mpr fun he => hne (h (Fin.ext he))

-- A fair global sign eliminates all odd moments.
theorem triple (a b c : ℝ) :
    ((1+a)*(1+b)*(1+c)+(1-a)*(1-b)*(1-c))/16 =
    (1+a*b+a*c+b*c)/8 := by ring

theorem response (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (h : p+q = 1) :
    p < p/(p+29/30*q) := by
  rw [lt_div_iff₀ (by positivity : 0 < p+29/30*q)]
  nlinarith

-- Written strings are read from the least significant end, cyclically.
def bit (w i : ℕ) : ℕ := w / 2^(i%16) % 2
def word4 (w i : ℕ) : ℕ :=
  bit w i + 2*bit w (i+1) + 4*bit w (i+2) + 8*bit w (i+3)
def win : ℕ := 0b1111010011000010
def lose : ℕ := 0b0000011010110111
def indices := List.range 16
def corr (w lag : ℕ) : ℕ :=
  (indices.map fun i => bit w i * bit w (i+lag)).sum
def collisions (w : ℕ) : ℕ :=
  (indices.map fun i =>
    ((List.range i).filter fun j => word4 w i == word4 w j).length).sum
def energy (w : ℕ) : ℤ :=
  (indices.map fun i => (2*(word4 w i : ℤ)-15)^2).sum

set_option maxRecDepth 4096 in
theorem same_pairs : indices.map (corr win) = indices.map (corr lose) := by decide

set_option maxRecDepth 4096 in
theorem distinct_outcomes : collisions win = 0 ∧ collisions lose = 4 := by decide

theorem same_energy : energy win = 1360 ∧ energy lose = 1360 := by decide

def histogram (w : ℕ) : List ℕ := indices.map fun j =>
  (indices.filter fun i => word4 w i == j || word4 w i == 15-j).length

def evenCount (w : ℕ) : ℕ :=
  (indices.filter fun i =>
    (bit w i + bit w (i+1) + bit w (i+2) + bit w (i+4)) % 2 == 0).length

set_option maxRecDepth 4096 in
theorem single_shaft : histogram win = List.replicate 16 2 ∧
    histogram lose = List.replicate 16 2 := by decide

theorem higher_order : evenCount win = 6 ∧ evenCount lose = 10 := by decide

end RaySpectrum
