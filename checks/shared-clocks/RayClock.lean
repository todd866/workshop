import Mathlib

/-! Algebra and payoff comparisons for CLOCK_RAY.md. The spectral and
weak-load limits, the crossing argument and their application are in the note. -/
namespace RayClock
noncomputable section

def charPoly (g x : ℝ) := (1/2+g-x)*(9/10+g-x)-g^2

theorem threshold (g : ℝ) : charPoly g 1 = 1/20-3/5*g := by
  unfold charPoly
  ring

theorem bridge (g : ℝ) : charPoly g 1 < 0 ↔ 1/12 < g := by
  rw [threshold]
  constructor <;> intro h <;> linarith

theorem eigen (g x : ℝ) (h : charPoly g x = 0) :
    let y := 1/2+g-x
    (1/2+g)*g-g*y=x*g ∧ (9/10+g)*y-g*g=x*y := by
  unfold charPoly at h
  dsimp
  exact ⟨by ring, by linarith⟩

theorem one : charPoly (3/20) (11/10) = 0 ∧ charPoly (3/20) (3/5) = 0 := by
  norm_num [charPoly]

theorem two (d : ℝ) (hd : d^2 = 13/100) (h : 0 < d) :
    charPoly (3/10) (1+d) = 0 ∧ charPoly (3/10) (1-d) = 0 ∧
    136/100 < 1+d ∧ 1+d < 137/100 := by
  unfold charPoly
  refine ⟨by linarith, by linarith, ?_, ?_⟩ <;> nlinarith

def level (x : ℝ) := 3+x+1/x
def weight (x : ℝ) := 1-1/x^2

theorem ray (x t : ℝ) (hx : x ≠ 0) :
    (3+x)*t - (-1/x)*t = level x*t ∧
    3*(-1/x)*t - t - (-1/x)^2*t = level x*((-1/x)*t) := by
  unfold level
  constructor <;> field_simp <;> ring

theorem above_band (x : ℝ) (hx : 1 < x) :
    0 < weight x ∧ 5 < level x := by
  have h : 0 < x := by linarith
  unfold weight level
  constructor
  · rw [sub_pos, div_lt_iff₀ (by positivity : 0 < x^2)]
    nlinarith
  · field_simp
    nlinarith

theorem tail (x : ℝ) (hx : x ≠ 0) :
    3-level x = -(1/x) + 1/(-(1/x)) := by
  unfold level
  field_simp
  ring

theorem impedance (z r x : ℝ) (h : z*r = 1+r^2)
    (hz : z+x-r = 0) : x*r = -1 := by
  linear_combination r*hz - h

theorem slope (x w m : ℝ) (hx : x ≠ 0)
    (h : -2*w = (1-x^2)*m) :
    (-2*w-m)*weight x = -2*w := by
  unfold weight
  field_simp
  nlinarith [show m*x^2=m+2*w by linarith]

theorem port_flux (p z q r e : ℝ)
    (h : z = -q+r-e*p) :
    p*z + q*p = p*r - e*p^2 := by
  rw [h]
  ring

theorem transformed (s q v H e Q : ℂ)
    (h : (H+e*s)*Q=s*q+v+e*q) :
    (H+e*s)*(s*Q-q)=s*v+(s^2-H)*q := by
  linear_combination s*h

theorem peak (w b Q V : ℝ) (hw : 0 < w) (hb : 0 < b) :
    ((w*V)^2+(w^2*Q)^2)/((2*w/b)*w) = b/2*(V^2+w^2*Q^2) := by
  field_simp

def reward (x : ℝ) := weight x * (2+1/(x*(3+x)))/8

theorem average (x : ℝ) (h : 1 < x) :
    weight x /4*(1/2+level x*(1/(2*(3+x)))) = reward x := by
  have hp : 0 < x := by linarith
  unfold reward level
  field_simp
  ring

theorem mixed :
    48/1000 < reward (11/10) ∧ reward (11/10) < 49/1000 := by
  norm_num [reward, weight]

theorem both (x : ℝ) (lo : 136/100 < x) (hi : x < 137/100) :
    12/100 < reward x ∧ reward x < 13/100 := by
  have hx : 0 < x := by linarith
  have hq : 0 < x*(3+x) := by positivity
  have k : 45/100 < weight x := by
    unfold weight
    rw [lt_sub_comm, div_lt_iff₀ (by positivity : 0 < x^2)]
    nlinarith
  have m : weight x < 47/100 := by
    unfold weight
    rw [sub_lt_comm, lt_div_iff₀ (by positivity : 0 < x^2)]
    nlinarith
  have a : 16/100 < 1/(x*(3+x)) := by
    rw [lt_div_iff₀ hq]
    nlinarith
  have b : 1/(x*(3+x)) < 17/100 := by
    rw [div_lt_iff₀ hq]
    nlinarith
  unfold reward
  constructor <;> nlinarith

def gap (p r a d c : ℝ) := (1-r)*(a+p*(d-2*a))+r*d-c

theorem compare (p r a d c : ℝ) :
    (1-c+(r+(1-r)*p)*d+(1-r)*(1-p)*a) -
    (1+(1-r)*p*a) = gap p r a d c := by
  unfold gap
  ring

theorem covariance (p r a d c : ℝ) :
    let mixedShare := 2*p*(1-p)*(1-r)
    let doubleShare := p^2+r*p*(1-p)
    let between := mixedShare*(1/2-p)*(a-c/2)+doubleShare*(1-p)*(d-c)
    let withinGroup := -mixedShare*c/4
    between + withinGroup = p*(1-p)*gap p r a d c := by
  dsimp [gap]
  ring

theorem reversal (a d : ℝ) (ha : 48/1000 < a) (hb : a < 49/1000)
    (hc : 12/100 < d) (hd : d < 13/100) :
    gap (1/10) 0 a d (6/100) < -(6/1000) ∧
    24/1000 < gap (1/10) (1/2) a d (6/100) ∧
    0 < gap 0 (1/2) a d (6/100) := by
  unfold gap
  exact ⟨by linarith, by linarith, by linarith⟩

theorem all_shares (a d p : ℝ) (ha : 48/1000 < a) (hb : a < 49/1000)
    (hc : 12/100 < d) (hp : 0 ≤ p) :
    24/1000 < gap p (1/2) a d (6/100) := by
  unfold gap
  nlinarith [mul_nonneg hp (show 0 ≤ d-2*a by linarith)]

theorem norm_tail (x : ℝ) (hx : 1 < x) :
    HasSum (fun k : ℕ => weight x * (1/x^2)^k) 1 := by
  have a : 0 < x := by linarith
  have b : 1/x^2 < 1 := by
    rw [div_lt_iff₀ (by positivity : 0 < x^2)]
    nlinarith
  have h := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ 1/x^2) b).mul_left (weight x)
  simpa only [weight, mul_inv_cancel₀ (sub_ne_zero.mpr (ne_of_gt b))] using h

theorem two_signs (a x y : ℝ) (hx : |x| < a) (hy : |y| < a) :
    -a + x < 0 ∧ 0 < a + y := by
  rw [abs_lt] at hx hy
  constructor <;> linarith

theorem loss_of_private_share (p r c : ℝ) (hp : 0 < p) (hq : p < 1)
    (hr : r < 1) (hc : 0 < c) :
    -(2*p*(1-p)*(1-r))*c/4 < 0 := by
  rw [neg_mul, neg_div]
  have h : 0 < 1-p := by linarith
  have k : 0 < 1-r := by linarith
  exact neg_lt_zero.mpr (by positivity)

theorem capture (p a b : ℝ) (hp : 0 < p) (hq : p < 1)
    (hb : 0 < b) (h : b < a) : p < p*a/(p*a+(1-p)*b) := by
  have ha : 0 < a := by linarith
  have j : 0 < 1-p := by linarith
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [mul_pos (mul_pos hp j) (sub_pos.mpr h)]

-- In the one-spring case the unit bound direction is (-1,3)/sqrt(10).
def received (sender receiver : ℝ) :=
  weight (11/10) / 2 * (9/10) * ((3*receiver-sender)^2/10)

theorem local_signal :
    received 2 1 = 189/24200 ∧ received 0 1 = 1701/24200 ∧
    received (-2) 1 = 4725/24200 ∧ received (-2) 1 = 25*received 2 1 := by
  norm_num [received, weight]

theorem hidden_sign (a : ℝ) : received a 0 = received (-a) 0 := by
  unfold received
  ring

theorem economic_bit (z : ℝ) (hz : |z| ≤ 1/50) :
    received 2 1 + z < 1/10 ∧ received 0 1 + z < 1/10 ∧
    1/10 < received (-2) 1 + z := by
  obtain ⟨a,b,c,_⟩ := local_signal
  rw [a,b,c]
  rw [abs_le] at hz
  exact ⟨by linarith, by linarith, by linarith⟩

theorem power_balance (g x y u v : ℝ) :
    g*(y-x)*u + g*(x-y)*v + g*(x-y)*(u-v) = 0 := by ring

theorem initial_power_derivatives :
    (3/20:ℝ)*(2-1)*1 = 3/20 ∧ (3/20:ℝ)*(-2-1)*1 = -9/20 := by
  norm_num

end
end RayClock
