import Mathlib

namespace ShellShock

/-- Coverage by a fixed nonzero stride. The zero residue fails for k > 1. -/
def good (k : ℕ) : ℕ := ((List.range k).filter fun d => Nat.gcd d k == 1).length

theorem tally : good 10 = 4 ∧ good 11 = 10 ∧ good 12 = 4 ∧ good 13 = 12 ∧
    good 14 = 6 ∧ good 15 = 8 := by decide

noncomputable section
/-- H = 5 for all sizes 10 through 15 under the shell budget. -/
def yieldAt (k : ℕ) : ℝ :=
  (((k:ℝ)*(k+1)-10)*good k)/(((k:ℝ)-1)*(1+1/20+1/(k:ℝ)))

def mixed (k : ℕ) (q : ℝ) : ℝ :=
  (1-q)*yieldAt k + q*(yieldAt (k-1)+yieldAt (k+1))/2

theorem rates :
    yieldAt 10 = 8000/207 ∧ yieldAt 11 = 26840/251 ∧ yieldAt 12 = 8760/187 ∧
    yieldAt 13 = 44720/293 ∧ yieldAt 14 = 168000/2041 ∧ yieldAt 15 = 55200/469 := by
  obtain ⟨a,b,c,d,e,f⟩ := tally
  norm_num [yieldAt,a,b,c,d,e,f]

def threshold : ℝ := 74230453609/119983782914

theorem cutoff (q : ℝ) :
    mixed 13 q < mixed 12 q ↔ threshold < q := by
  obtain ⟨a,b,c,d,e,f⟩ := rates
  norm_num [mixed,threshold,a,b,c,d,e,f]
  constructor <;> intro h <;> linarith

theorem left (q : ℝ) (h : threshold < q) : mixed 11 q < mixed 12 q := by
  obtain ⟨a,b,c,d,e,f⟩ := rates
  unfold threshold at h
  norm_num [mixed,a,b,c,d,e,f]
  linarith

theorem localPeak (q : ℝ) (h : threshold < q) :
    mixed 11 q < mixed 12 q ∧ mixed 13 q < mixed 12 q :=
  ⟨left q h,(cutoff q).mpr h⟩

/-- The 13 contribution cancels. The remaining comparison is 15 vs 11
    on shocked copies and 14 vs 12 on unshocked copies. -/
theorem dominates (q : ℝ) (hi : q ≤ 1) :
    mixed 12 q < mixed 14 q := by
  obtain ⟨a,b,c,d,e,f⟩ := rates
  norm_num [mixed,a,b,c,d,e,f]
  linarith

theorem paired : yieldAt 12 * yieldAt 14 < yieldAt 11 * yieldAt 13 ∧
    yieldAt 11 * yieldAt 13 < yieldAt 13 * yieldAt 15 := by
  obtain ⟨a,b,c,d,e,f⟩ := rates
  norm_num [a,b,c,d,e,f]

/-- Growth of the fraction in a pair, before mutation. -/
theorem selection (q x y : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1)
    (hx : 0 < x) (hy : 0 < y) :
    x/(x+y) < x*mixed 12 q/(x*mixed 12 q + y*mixed 13 q) ↔ threshold < q := by
  have hp : 0 < mixed 12 q ∧ 0 < mixed 13 q := by
    obtain ⟨a,b,c,d,e,f⟩ := rates
    norm_num [mixed,a,b,c,d,e,f]
    constructor <;> linarith
  obtain ⟨u,v⟩ := hp
  rw [← cutoff,div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h
    by_contra! he
    nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ x*y by positivity)]
  · intro h
    nlinarith [mul_lt_mul_of_pos_left h (show 0 < x*y by positivity)]

theorem widerTally : good 16 = 8 ∧ good 17 = 16 ∧ good 18 = 6 ∧
    good 19 = 18 ∧ good 20 = 8 := by decide

/-- H = 6 for sizes 16 through 20. -/
def wider (k : ℕ) : ℝ :=
  (((k:ℝ)*(k+1)-12)*good k)/(((k:ℝ)-1)*(1+1/20+1/(k:ℝ)))

theorem nextPeak :
    let s := (wider 17 + wider 19)/2
    mixed 12 1 < s ∧ (wider 16 + wider 18)/2 < s ∧
      (wider 18 + wider 20)/2 < s := by
  obtain ⟨a,b,c,d,e⟩ := widerTally
  obtain ⟨_,u,_,v,_,_⟩ := rates
  norm_num [mixed,wider,a,b,c,d,e,u,v]

end
end ShellShock
