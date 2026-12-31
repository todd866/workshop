import Unification.Signalling.DisplaySequence

/-! Growth under two opposite audience biases. Integer arithmetic clears
denominators. Biological use assumes positive net reproductive output. -/
namespace Unification.Signalling.PolarityGrowth

/-- Scale the payoff by 2 n² for a policy using the first label u/n
of the time. Changing labels between independent encounters costs c. -/
def payoff (m d c n u : Int) : Int :=
  2*n*(m*n+d*(2*u-n))-4*c*u*(n-u)

/-- Excess paired growth over a fixed label, scaled by 4 N².
h/N is four times the product of the two label probabilities. -/
def excess (m d c N h : Int) : Int :=
  h*(4*N*(d*d-m*c)+c*c*h)

theorem paired (m d c n u : Int) :
    payoff m d c n u * payoff m (-d) c n u -
      payoff m d c n 0 * payoff m (-d) c n 0 =
      excess m d c (n*n) (4*u*(n-u)) := by
  unfold payoff excess
  grind

theorem ceiling (n u : Int) : n*n-4*u*(n-u) = (n-2*u)*(n-2*u) := by grind

/-- No intermediate mixing rate can strictly beat both endpoints. -/
theorem endpoint (m d c N h : Int) (hc : 0 ≤ c) (ha : 0 ≤ h) (hb : h ≤ N) :
    excess m d c N h ≤ 0 ∨ excess m d c N h ≤ excess m d c N N := by
  have pos := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hc hc) ha)
    (show 0 ≤ N-h by omega)
  have eq : h*excess m d c N N - N*excess m d c N h = N*(c*c*h*(N-h)) := by
    unfold excess
    clear pos hc ha hb
    grind
  have weighted := Int.mul_nonneg (show 0 ≤ N by omega) pos
  by_cases he : excess m d c N h ≤ 0
  · exact Or.inl he
  right
  apply Classical.byContradiction
  intro bad
  have q := Int.mul_nonneg (show 0 ≤ N-h by omega) (show 0 ≤ excess m d c N h by omega)
  have e : (N-h)*excess m d c N h = N*excess m d c N h - h*excess m d c N h := by rw [Int.sub_mul]
  have hp : 0 < h := by
    apply Classical.byContradiction
    intro h0
    have : h = 0 := by omega
    subst h
    simp [excess] at he
  have s := Int.mul_pos hp (show 0 < excess m d c N h - excess m d c N N by omega)
  rw [Int.mul_sub] at s
  omega

theorem accessible (N h : Int) (hh : 0 < h) :
    0 < excess 5328 888 148 N h := by
  unfold excess
  exact Int.mul_pos hh (by omega)

theorem barrier (N h : Int) (hh : 0 < h) :
    0 < excess 5328 888 149 N h ↔ 21312*N < 22201*h := by
  unfold excess
  constructor
  · intro hp
    apply Classical.byContradiction
    intro bad
    have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hh)
      (show 4*N*(888*888-5328*149)+149*149*h ≤ 0 by omega)
    omega
  · intro hp
    exact Int.mul_pos hh (by omega)

theorem loss (N h : Int) (hh : 0 < h) (hb : h ≤ N) :
    excess 5328 888 150 N h < 0 := by
  unfold excess
  exact Int.mul_neg_of_pos_of_neg hh (by omega)

end Unification.Signalling.PolarityGrowth
