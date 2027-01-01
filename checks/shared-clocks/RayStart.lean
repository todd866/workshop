import Mathlib

/- Mechanical identities and exact signs of the small-start coefficients.
   The long-time estimates and transform argument are in CLOCK_RAY_START.md. -/
namespace RayStart
noncomputable section

theorem work (f s c d v : ℝ) :
    (-f*c*(d*s+f*c*v))*v + (-s*(d*s+f*c*v))*d =
    -(d*s+f*c*v)^2 := by ring

theorem impulse (f s c d v : ℝ) (h : c^2+s^2 = 1) :
    -f*c*(d*s+f*c*v) =
    -(2*f*d*s*c+f^2*(c^2-s^2)*v)/2 - f^2*v/2 := by
  linear_combination -(f^2*v/2)*h

theorem cancelPair (x y : ℝ) :
    x^2*y + (-x)^2*(-y) = 0 := by ring

theorem momentum (f g : ℝ) : (5*f)/5 + (-f) = 0 ∧
    (5*f)/5*g+(-f)*g = 0 := by constructor <;> ring

theorem energy (w : ℝ) :
    (5*(2*w/5)^2+5*(w/5)^2+w^2)/10 = w^2/5 := by ring

theorem mode (x : ℝ) (h : x^2+x=1) :
    1-x=x*x ∧ (3+x)*(2-x)/10 = 1/2 := by
  constructor <;> nlinarith

theorem squareEquation (a b k d : ℝ) :
    (6*b*(-d*b-k*a)+2*a*(-d*(-d*b-k*a)-k*b))+
    3*d*(2*b^2+2*a*(-d*b-k*a))+(2*d^2+4*k)*(2*a*b)+4*d*k*a^2=0 := by ring

theorem modulus (u v c K : ℝ) :
    u^2+c*u*v+K*v^2 = (u+c*v/2)^2+(K-c^2/4)*v^2 := by ring

theorem division (u v a b c y : ℝ) :
    (-b*y)*(u+v*c/2)-(a+b*c/2)*(-v*y) = -(b*u-a*v)*y := by ring

def K (x : ℝ) := (3/5)*(3+x)
def d₀ (x k : ℝ) := (2/5)*(4*k-K x)-K x*(13/10)
def d₁ (x k : ℝ) := (9/10)*(13/10)+4*k-K x
def n₀ (x k : ℝ) := 8/25+2*k-K x
def moment (x k : ℝ) :=
  K x*(17/10*d₀ x k-n₀ x k*d₁ x k) /
  ((d₀ x k)^2 + (d₀ x k)*(d₁ x k)/2 + K x*(d₁ x k)^2)

theorem denom (x k : ℝ) (hx : 0 < x) (hk : k ≤ 64/100) :
    0 < (d₀ x k)^2 + (d₀ x k)*(d₁ x k)/2 + K x*(d₁ x k)^2 := by
  have ht : 1 < K x := by unfold K; linarith
  have hv : d₀ x k < 0 := by unfold d₀ K; linarith
  nlinarith [sq_pos_of_neg hv, sq_nonneg (d₀ x k/2 + d₁ x k/2),
    mul_nonneg (sub_nonneg.mpr ht.le) (sq_nonneg (d₁ x k))]

theorem reducePowers (x : ℝ) (h : x^2+x=1) :
    x^4=2-3*x ∧ x^3=2*x-1 ∧ x^2=1-x := by
  refine ⟨?_,?_,by linarith⟩
  · linear_combination (x^2-x+2)*h
  · linear_combination (x-1)*h

theorem bracket (x : ℝ) (hx : 0 < x) (h : x^2+x=1) :
    618033/1000000 < x ∧ x < 618034/1000000 := by
  constructor
  · by_contra! hc
    nlinarith
  · by_contra! hc
    nlinarith

def scale (x a b c d : ℝ) := -2*(a-d+x*(b-c))

theorem at58 (x : ℝ) (hx : 0 < x) (h : x^2+x=1) :
    moment x (58/100) = -41730880/57387429 - (24116545/114774858)*x := by
  unfold moment
  rw [div_eq_iff (denom x (58/100) hx (by norm_num)).ne']
  obtain ⟨e4,e3,e2⟩ := reducePowers x h
  unfold n₀ d₀ d₁ K
  ring_nf
  simp only [e4,e3,e2]
  ring

theorem at60 (x : ℝ) (hx : 0 < x) (h : x^2+x=1) :
    moment x (60/100) = -1931227/2746678 - (550223/2746678)*x := by
  unfold moment
  rw [div_eq_iff (denom x (60/100) hx (by norm_num)).ne']
  obtain ⟨e4,e3,e2⟩ := reducePowers x h
  unfold n₀ d₀ d₁ K
  ring_nf
  simp only [e4,e3,e2]
  ring

theorem at62 (x : ℝ) (hx : 0 < x) (h : x^2+x=1) :
    moment x (62/100) = -147545870/217190501 - (82601205/434381002)*x := by
  unfold moment
  rw [div_eq_iff (denom x (62/100) hx (by norm_num)).ne']
  obtain ⟨e4,e3,e2⟩ := reducePowers x h
  unfold n₀ d₀ d₁ K
  ring_nf
  simp only [e4,e3,e2]
  ring

theorem at64 (x : ℝ) (hx : 0 < x) (h : x^2+x=1) :
    moment x (64/100) = -401547305/612089313 - (36683520/204029771)*x := by
  unfold moment
  rw [div_eq_iff (denom x (64/100) hx (by norm_num)).ne']
  obtain ⟨e4,e3,e2⟩ := reducePowers x h
  unfold n₀ d₀ d₁ K
  ring_nf
  simp only [e4,e3,e2]
  ring

theorem at38 (x : ℝ) (hx : 0 < x) (h : x^2+x=1) :
    moment x (38/100) = -138285530/146788169 - (71492145/293576338)*x := by
  unfold moment
  rw [div_eq_iff (denom x (38/100) hx (by norm_num)).ne']
  obtain ⟨e4,e3,e2⟩ := reducePowers x h
  unfold n₀ d₀ d₁ K
  ring_nf
  simp only [e4,e3,e2]
  ring

theorem at36 (x : ℝ) (hx : 0 < x) (h : x^2+x=1) :
    moment x (36/100) = -673105/702658 - (166035/702658)*x := by
  unfold moment
  rw [div_eq_iff (denom x (36/100) hx (by norm_num)).ne']
  obtain ⟨e4,e3,e2⟩ := reducePowers x h
  unfold n₀ d₀ d₁ K
  ring_nf
  simp only [e4,e3,e2]
  ring

theorem at34 (x : ℝ) (hx : 0 < x) (h : x^2+x=1) :
    moment x (34/100) = -815745220/838719717 - (126758035/559146478)*x := by
  unfold moment
  rw [div_eq_iff (denom x (34/100) hx (by norm_num)).ne']
  obtain ⟨e4,e3,e2⟩ := reducePowers x h
  unfold n₀ d₀ d₁ K
  ring_nf
  simp only [e4,e3,e2]
  ring

theorem at32 (x : ℝ) (hx : 0 < x) (h : x^2+x=1) :
    moment x (32/100) = -593234855/601587899 - (129200160/601587899)*x := by
  unfold moment
  rw [div_eq_iff (denom x (32/100) hx (by norm_num)).ne']
  obtain ⟨e4,e3,e2⟩ := reducePowers x h
  unfold n₀ d₀ d₁ K
  ring_nf
  simp only [e4,e3,e2]
  ring

theorem right (x : ℝ) (hx : 0 < x) (h : x^2+x=1) :
    21693/100000 < scale x (moment x (58/100)) (moment x (60/100)) (moment x (62/100)) (moment x (64/100)) ∧
    scale x (moment x (58/100)) (moment x (60/100)) (moment x (62/100)) (moment x (64/100)) < 21694/100000 := by
  rw [at58 x hx h, at60 x hx h, at62 x hx h, at64 x hx h]
  obtain ⟨lo,hi⟩ := bracket x hx h
  unfold scale
  constructor <;> nlinarith

theorem left (x : ℝ) (hx : 0 < x) (h : x^2+x=1) :
    -6334/100000 < scale x (moment x (38/100)) (moment x (36/100)) (moment x (34/100)) (moment x (32/100)) ∧
    scale x (moment x (38/100)) (moment x (36/100)) (moment x (34/100)) (moment x (32/100)) < -6333/100000 := by
  rw [at38 x hx h, at36 x hx h, at34 x hx h, at32 x hx h]
  obtain ⟨lo,hi⟩ := bracket x hx h
  unfold scale
  constructor <;> nlinarith

end
end RayStart
