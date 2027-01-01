import Mathlib

/- Algebra and order steps for CLOCK_RAY_SPREAD.md. Wave scattering,
   averaging, differentiation, endpoint limits and convergence are on paper. -/
namespace RaySpread
noncomputable section

theorem closedGate (x y : ℝ) (h : |x-y| ≤ 1) :
    max 0 (x-y-1) = 0 ∧ max 0 (y-x-1) = 0 := by
  rw [abs_le] at h
  exact ⟨max_eq_left (by linarith), max_eq_left (by linarith)⟩

theorem springWork (p v w : ℝ) : -p*v+p*w = -p*(v-w) := by ring

theorem singleHit (x y b : ℝ) (hy : y ≤ 2*b) (h : 1 ≤ x+y) :
    1-x ≤ 2*b := by linarith

theorem thinWindow (M L b : ℝ) (h : M ≤ 2*b+L*M)
    (hm : 0 ≤ M) (hl : L ≤ 1/2) : M ≤ 4*b := by nlinarith

theorem quadrature (a b Jx Jy : ℝ) (h : Jx = -b) (k : Jy = a) :
    a*Jx+b*Jy = 0 ∧ a*Jy-b*Jx = a^2+b^2 := by
  rw [h,k]
  constructor <;> ring

theorem moment (r s c : ℝ) :
    (-s)*(c*r)+c*(s*r) = 0 ∧ c*(c*r)-(-s)*(s*r) = (c^2+s^2)*r := by
  constructor <;> ring

theorem twoEnds (a b c d f : ℝ) :
    (a*(b-d)*f-b*(a-c)*f) + (c*(d-b)*f-d*(c-a)*f) = 0 := by ring

theorem hamiltonian (F G : ℝ) : F*G+G*(-F) = 0 := by ring

theorem sourceShare (a b c d f g : ℝ) :
    2*(a*((b-d)*f+b*g) + b*(-(a-c)*f-a*g)) =
    -2*f*(a*d-b*c) := by ring

theorem distance (a b c d : ℝ) (hn : a^2+b^2+c^2+d^2 = 1) :
    (a-c)^2+(b-d)^2 = 1-2*(a*c+b*d) := by linarith

theorem flowSquare (a b c d f : ℝ) (hn : a^2+b^2+c^2+d^2 = 1) :
    (-2*f*(a*d-b*c))^2 =
      f^2*(4*(a^2+b^2)*(c^2+d^2)-((a-c)^2+(b-d)^2-1)^2) := by
  rw [distance a b c d hn]
  ring

theorem ratioDerivative (x y P Q : ℝ) (ht : x+y = 1) (hz : x-y ≤ P-Q) :
    2*(x*Q-y*P)+(x-y)*(1-P-Q) ≤ 0 := by
  nlinarith [congrArg (fun u : ℝ => u*(P-Q)) ht]

theorem bridge (L z B H : ℝ) (hz : 0 < z)
    (hL : 0 ≤ L) (hH : H ≤ B*z) (h : L*B < 1) :
    L*H < z := by
  nlinarith [mul_le_mul_of_nonneg_left hH hL, mul_lt_mul_of_pos_right h hz]

theorem noBalance (L B top : ℝ) (h : top < L*B) (d : ℝ)
    (hd : d ≤ top) (hh : L*B = d) : False := by linarith

theorem critical (g l b d : ℝ) (hg : 0 < g) (hd : 0 < d)
    (hl : 2*g*l = 1) : l*b < d ↔ b/(2*d) < g := by
  rw [div_lt_iff₀ (by positivity : 0 < 2*d)]
  rw [← mul_lt_mul_iff_right₀ (by positivity : 0 < 2*g)]
  rw [← mul_assoc,hl]
  constructor <;> intro h <;> linarith

theorem rootRange (t : ℝ) (ht : 0 < t) (h : t^4 = 2) :
    11892/10000 < t ∧ t < 11893/10000 := by
  constructor
  · by_contra! hc
    have m := pow_le_pow_left₀ ht.le hc 4
    norm_num at m
    linarith
  · by_contra! hc
    have m := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 11893/10000) hc 4
    norm_num at m
    linarith

theorem ratioBracket (t : ℝ) (ht : 0 < t) (h : t^4 = 2) :
    857/10000 < (1-t/2)/(2*(4/t-1)) ∧
    (1-t/2)/(2*(4/t-1)) < 858/10000 := by
  obtain ⟨lo,hi⟩ := rootRange t ht h
  have hp : 0 < 4/t-1 := by field_simp; linarith
  rw [lt_div_iff₀ (by positivity : 0 < 2*(4/t-1)),
      div_lt_iff₀ (by positivity : 0 < 2*(4/t-1))]
  constructor <;> field_simp <;> nlinarith

theorem depth (n : ℕ) :
    (2:ℝ)/3*((5/2:ℝ)^(n+1)-1) =
      1+5/2*(2/3*((5/2:ℝ)^n-1)) := by
  rw [pow_succ]
  ring

theorem slopeOrder (a b : ℝ) (hb : 0 ≤ b) (ha : b ≤ a) :
    (1+a+a^2)/(1+a+a^2+a^3) ≤ (1+b+b^2)/(1+b+b^2+b^3) := by
  have h : 0 ≤ a := hb.trans ha
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ (a-b)*(a^2+a*b+b^2+a*b*(a+b)+a^2*b^2) :=
    mul_nonneg (sub_nonneg.mpr ha) (by positivity)
  linarith

theorem rootLoss (a : ℝ) (ha : 0 ≤ a) :
    a^4-a^7 = (a^4*(1-a^4))*((1+a+a^2)/(1+a+a^2+a^3)) := by
  field_simp
  ring

theorem fractionalSign (a b : ℝ) (hb : 0 ≤ b) (ha : b ≤ a)
    (hs : a^4+b^4 = 1) : a^4-b^4 ≤ a^7-b^7 := by
  have h := mul_le_mul_of_nonneg_left (slopeOrder a b hb ha)
    (by positivity : 0 ≤ a^4*b^4)
  have ea := rootLoss a (hb.trans ha)
  have eb := rootLoss b hb
  rw [show 1-a^4=b^4 by linarith] at ea
  rw [show 1-b^4=a^4 by linarith, mul_comm (b^4) (a^4)] at eb
  linarith

theorem turningTest (x y D z : ℝ) (hz : 0 < z) (he : 4*x*y=z^2)
    (hd : 1 ≤ D) (hu : D < 1+z) :
    0 < 4*x*y - (D-1)^2 := by
  nlinarith [mul_pos (show 0 < z-(D-1) by linarith) (show 0 < z+(D-1) by linarith)]

theorem sumEdges {ι : Type} (I : Finset ι) (a b c d f : ι → ℝ) :
    ∑ i ∈ I, ((a i*(b i-d i)*f i-b i*(a i-c i)*f i) +
      (c i*(d i-b i)*f i-d i*(c i-a i)*f i)) = 0 := by
  exact Finset.sum_eq_zero fun i _ => twoEnds (a i) (b i) (c i) (d i) (f i)

end
end RaySpread
