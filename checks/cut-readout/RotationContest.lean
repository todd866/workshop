import Mathlib

noncomputable section
namespace RotationContest
open Filter Topology

/-- Two opposite first harmonics on four equally spaced points of a ring. -/
def wave (a b : ℂ) : Fin 4 → ℂ :=
  ![a+b, Complex.I*(a-b), -(a+b), -Complex.I*(a-b)]

def read (s : ℂ) (w : Fin 4 → ℂ) :=
  (w 0 - s*Complex.I*w 1 - w 2 + s*Complex.I*w 3)/4

theorem resolve (a b : ℂ) :
    read 1 (wave a b) = a ∧ read (-1) (wave a b) = b := by
  norm_num [read,wave,Matrix.cons_val]
  constructor
  · linear_combination (b-a)/2 * Complex.I_sq
  · linear_combination (a-b)/2 * Complex.I_sq

def takePort (s c d : ℂ) (w : Fin 4 → ℂ) :=
  (fun i => w i + (c-1)*read s w*wave ((1+s)/2) ((1-s)/2) i, d*read s w)

theorem plus (a b c d : ℂ) :
    takePort 1 c d (wave a b) = (wave (c*a) b, d*a) := by
  rw [takePort, (resolve a b).1]
  congr 1
  funext i
  fin_cases i <;> norm_num [wave,Matrix.cons_val] <;> ring

theorem minus (a b c d : ℂ) :
    takePort (-1) c d (wave a b) = (wave a (c*b), d*b) := by
  rw [takePort, (resolve a b).2]
  congr 1
  funext i
  fin_cases i <;> norm_num [wave,Matrix.cons_val] <;> ring

theorem restore (c d x y : ℝ) (h : c^2+d^2=1) :
    c*(c*x-d*y)+d*(d*x+c*y)=x ∧ -d*(c*x-d*y)+c*(d*x+c*y)=y := by
  constructor
  · linear_combination x*h
  · linear_combination y*h

theorem conserve (c d x y : ℝ) (h : c^2+d^2=1) :
    (c*x-d*y)^2+(d*x+c*y)^2=x^2+y^2 := by
  linear_combination (x^2+y^2)*h

def harvest (s t c d : ℂ) (w : Fin 4 → ℂ) :=
  ‖(takePort s c d w).2‖^2 + ‖(takePort t c d (takePort s c d w).1).2‖^2

theorem yields (a b c d : ℂ) :
    harvest 1 1 c d (wave a b) = ‖d‖^2*((1+‖c‖^2)*‖a‖^2) ∧
    harvest (-1) (-1) c d (wave a b) = ‖d‖^2*((1+‖c‖^2)*‖b‖^2) ∧
    harvest 1 (-1) c d (wave a b) = ‖d‖^2*(‖a‖^2+‖b‖^2) ∧
    harvest (-1) 1 c d (wave a b) = ‖d‖^2*(‖a‖^2+‖b‖^2) := by
  simp only [harvest, plus, minus, norm_mul]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- Divide all fitnesses by the same positive extraction fraction. -/
def pureRate (a r : ℝ) := (1+r)*a
def mixedRate (a b μ : ℝ) :=
  (a+b)*((1-μ)+μ*(a/(a+b)*(b/(a+b))+b/(a+b)*(a/(a+b))))
def leak (a b μ : ℝ) := (a+b)*μ*(a/(a+b))^2

theorem account (a b μ : ℝ) (h : 0 < a+b) :
    mixedRate a b μ + leak a b μ + leak b a μ = a+b := by
  unfold mixedRate leak
  rw [add_comm b a]
  field_simp
  ring

theorem individual (a b : ℝ) (hb : 0 < b) (h : b < a) : a/(a+b) > 1/2 := by
  rw [gt_iff_lt, lt_div_iff₀ (by linarith : 0 < a+b)]
  linarith

theorem group (a b r : ℝ) :
    pureRate a r < a+b ↔ r*a < b := by unfold pureRate; constructor <;> intro h <;> linarith

theorem threshold (a b r μ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    pureRate a r < mixedRate a b μ ↔ μ < (b-r*a)*(a+b)/(a^2+b^2) := by
  unfold pureRate mixedRate
  field_simp
  constructor <;> intro h <;> linarith

theorem ordering (a b r : ℝ) (h : b ≤ a) (hr : 0 ≤ r) :
    pureRate b r ≤ pureRate a r :=
  mul_le_mul_of_nonneg_left h (by positivity)

/-- A pure lineage produces U copies and receives b copies per mixed parent.
Divide by the number of mixed pairs after reproduction. -/
def nextRatio (U L b x : ℝ) := (U*x+b)/L

theorem ratioStep (U L b x m : ℝ) (hm : 0 < m) (hl : 0 < L) :
    (U*x+b*m)/(L*m) = nextRatio U L b (x/m) := by
  unfold nextRatio
  field_simp

theorem attract (U L b x : ℝ) (hu : 0 ≤ U) (hl : U < L) :
    Tendsto (fun n : ℕ => (nextRatio U L b)^[n] x) atTop (𝓝 (b/(L-U))) := by
  have h : 0 < L := by linarith
  have e : ∀ n : ℕ, (nextRatio U L b)^[n] x =
      b/(L-U)+(U/L)^n*(x-b/(L-U)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, nextRatio, pow_succ]
      have ht : 0 < L-U := by linarith
      field_simp
      ring
  simp_rw [e]
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hu h.le)
    ((div_lt_one h).mpr hl)
  simpa using (hh.mul_const (x-b/(L-U))).const_add (b/(L-U))

theorem loss (U L b x : ℝ) (hl : 0 < L) (hu : L ≤ U) (hb : 0 < b) (hx : 0 ≤ x)
    (n : ℕ) : x+n*(b/L) ≤ (nextRatio U L b)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', nextRatio, le_div_iff₀ hl, Nat.cast_succ]
    have hp : 0 ≤ (nextRatio U L b)^[n] x := le_trans (by positivity) ih
    have hh := mul_le_mul_of_nonneg_right hu hp
    have hi := mul_le_mul_of_nonneg_right ih hl.le
    rw [add_mul (n:ℝ) 1, one_mul, ← add_assoc, add_mul, div_mul_cancel₀ _ hl.ne']
    linarith

theorem share (U V L b d x y : ℝ) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (h1 : U < L) (h2 : V < L) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    Tendsto (fun n : ℕ => 1 / (1 + (nextRatio U L b)^[n] x + (nextRatio V L d)^[n] y))
      atTop (𝓝 (1 / (1 + b/(L-U) + d/(L-V)))) := by
  have hp : 0 < L-U := by linarith
  have hq : 0 < L-V := by linarith
  exact tendsto_const_nhds.div (((attract U L b x hu h1).const_add 1).add
    (attract V L d y hv h2)) (by positivity)

theorem exampleShare (x y : ℝ) :
    let U := pureRate 2 (1/4)
    let V := pureRate 1 (1/4)
    let L := mixedRate 2 1 (1/10)
    let b := leak 2 1 (1/10)
    let d := leak 1 2 (1/10)
    Tendsto (fun n : ℕ => 1 / (1 + (nextRatio U L b)^[n] x + (nextRatio V L d)^[n] y))
      atTop (𝓝 (19/27)) := by
  intro U V L b d
  have h := share U V L b d x y (by norm_num [U,pureRate]) (by norm_num [V,pureRate])
    (by norm_num [U,L,pureRate,mixedRate]) (by norm_num [V,L,pureRate,mixedRate])
    (by norm_num [b,leak]) (by norm_num [d,leak])
  rw [show 1 / (1 + b/(L-U) + d/(L-V)) = 19/27 by
    norm_num [U,V,L,b,d,pureRate,mixedRate,leak]] at h
  exact h

/-- Unit probes in any two-dimensional real wave basis. Sum the energy of the
second reading across the two unit inputs after attenuation along the first probe. -/
theorem overlap (a b x y c : ℝ) (hu : a^2+b^2=1) (hv : x^2+y^2=1) :
    (x+(c-1)*a*(a*x+b*y))^2+(y+(c-1)*b*(a*x+b*y))^2 =
    1-(1-c^2)*(a*x+b*y)^2 := by
  linear_combination (c-1)^2*(a*x+b*y)^2*hu + hv

theorem fullMixLoss (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) (h : b ≤ a) (hr : 0 ≤ r) :
    mixedRate a b 1 ≤ pureRate a r := by
  unfold pureRate mixedRate
  field_simp
  nlinarith [mul_nonneg hr (show 0 ≤ a+b by positivity)]

/-- Complete population-wide random pairing, with fair order of contact. -/
def fit (a r x : ℝ) := a*((1-x)+x*(1+r)/2)
def offspring (a b r x : ℝ) := x*fit a r x+(1-x)*fit b r (1-x)
def update (a b r x : ℝ) := x*fit a r x/offspring a b r x

theorem regroup (a b r x : ℝ) :
    2*offspring a b r x = x^2*pureRate a r + (1-x)^2*pureRate b r +
       2*x*(1-x)*(a+b) := by
  unfold offspring fit pureRate
  ring

theorem invasion (a b r : ℝ) : fit a r 1 < fit b r 0 ↔ a*(1+r)/2 < b := by
  unfold fit
  ring_nf

theorem incentive (a b r x : ℝ) :
    fit a r x - fit b r (1-x) =
      a-b*(1+r)/2-(1-r)*(a+b)*x/2 := by unfold fit; ring

theorem mixedShare :
    2*(2/3:ℝ)*(1-2/3)*(8+7)/(2*offspring 8 7 (1/3) (2/3)) = 15/28 := by
  norm_num [offspring,fit]

def step := update 8 7 (1/3)
def denom (x : ℝ) := 14+2*x+15*x*(1-x)

theorem stepError (x : ℝ) (hx : 0 < x) (hy : x < 1) :
    step x - 2/3 = (x-2/3)*((14+2*x)/denom x) := by
  have hp : 0 < denom x := by
    unfold denom
    have : 0 < 1-x := by linarith
    positivity
  have e : offspring 8 7 (1/3) x = denom x / 3 := by unfold offspring fit denom; ring
  rw [step, update, e, fit]
  field_simp
  unfold denom
  ring

theorem invariant (x δ : ℝ) (hd : 0 < δ) (hs : δ ≤ 1/3) (hx : δ ≤ x) (hy : x ≤ 1-δ) :
    δ ≤ step x ∧ step x ≤ 1-δ ∧
    |step x - 2/3| ≤ |x-2/3| * (1-15*δ^2/31) := by
  have a : 0 < x := by linarith
  have b : x < 1 := by linarith
  have q : δ^2 ≤ x*(1-x) := by
    rw [sq]
    exact mul_le_mul hx (by linarith) hd.le a.le
  have hp : 0 < denom x := by unfold denom; nlinarith
  have bound : denom x ≤ 31 := by unfold denom; nlinarith
  let z := (14+2*x)/denom x
  have hz : 0 ≤ z := by unfold z; positivity
  have hu : z ≤ 1 := by unfold z; rw [div_le_iff₀ hp]; unfold denom; nlinarith
  have ht : z ≤ 1-15*δ^2/31 := by
    apply (div_le_iff₀ hp).mpr
    have h := mul_le_mul_of_nonneg_left bound (sq_nonneg δ)
    unfold denom at *
    nlinarith only [q,h]
  have e : step x - 2/3 = (x-2/3)*z := stepError x a b
  refine ⟨?_,?_,?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx) hz,
      mul_nonneg (show 0 ≤ 2/3-δ by linarith) (sub_nonneg.mpr hu)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hy) hz,
      mul_nonneg (show 0 ≤ 1-δ-2/3 by linarith) (sub_nonneg.mpr hu)]
  · rw [e,abs_mul,abs_of_nonneg hz]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)

theorem convergence (x : ℝ) (hx : 0 < x) (hy : x < 1) :
    Tendsto (fun n : ℕ => step^[n] x) atTop (𝓝 (2/3)) := by
  let δ := min (1/3 : ℝ) (min x (1-x))
  have hd : 0 < δ := lt_min (by norm_num) (lt_min hx (by linarith))
  have hs : δ ≤ 1/3 := min_le_left _ _
  let c := 1-15*δ^2/31
  have hc : 0 ≤ c := by unfold c; nlinarith
  have hl : c < 1 := by unfold c; nlinarith
  have h (n : ℕ) : δ ≤ step^[n] x ∧ step^[n] x ≤ 1-δ ∧
      |step^[n] x - 2/3| ≤ |x-2/3| * c^n := by
    induction n with
    | zero =>
      have h0 : δ ≤ x := le_trans (min_le_right _ _) (min_le_left _ _)
      have h1 : δ ≤ 1-x := le_trans (min_le_right _ _) (min_le_right _ _)
      simp only [Function.iterate_zero_apply, pow_zero, mul_one]
      exact ⟨h0,by linarith, le_rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ, ← mul_assoc]
      obtain ⟨a,b,d⟩ := invariant _ _ hd hs ih.1 ih.2.1
      exact ⟨a,b,d.trans (mul_le_mul_of_nonneg_right ih.2.2 hc)⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun n => (h n).2.2)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc hl).const_mul |x-2/3|)

def between (a b r x : ℝ) :=
  (x^2*pureRate a r + x*(1-x)*(a+b))/(2*offspring a b r x)-x
def withinPair (a b r x : ℝ) :=
  x*(1-x)*(a-b)/(2*offspring a b r x)

theorem multilevel (a b r x : ℝ) (h : 0 < offspring a b r x) :
    update a b r x - x = between a b r x + withinPair a b r x := by
  unfold update between withinPair
  field_simp
  unfold fit pureRate
  ring

theorem balance :
    between 8 7 (1/3) (2/3) = -1/56 ∧ withinPair 8 7 (1/3) (2/3) = 1/56 := by
  norm_num [between,withinPair,offspring,fit,pureRate]

theorem extinction (a b r x : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 ≤ r) (ht : r ≤ 1) (bias : b < a*(1+r)/2)
    (hx : 0 < x) (hy : x < 1) :
    Tendsto (fun n : ℕ => (update a b r)^[n] x) atTop (𝓝 1) := by
  let c := b/(a*(1+r)/2)
  have hpos : 0 < a*(1+r)/2 := by positivity
  have hc : 0 < c := by unfold c; positivity
  have hl : c < 1 := (div_lt_one hpos).mpr bias
  have bound (y : ℝ) (h : 0 < y) (k : y < 1) :
      0 < update a b r y ∧ update a b r y < 1 ∧
      (1-update a b r y)/update a b r y ≤ (1-y)/y*c := by
    have e : 0 < 1-y := by linarith
    have f : a*(1+r)/2 ≤ fit a r y := by
      unfold fit
      nlinarith [mul_nonneg ha.le (mul_nonneg e.le (sub_nonneg.mpr ht))]
    have g : fit b r (1-y) ≤ b := by
      unfold fit
      nlinarith [mul_nonneg hb.le (mul_nonneg e.le (sub_nonneg.mpr ht))]
    have fp : 0 < fit a r y := hpos.trans_le f
    have gp : 0 < fit b r (1-y) := by unfold fit; rw [sub_sub_cancel]; positivity
    have op : 0 < offspring a b r y := by unfold offspring; positivity
    have up : 0 < update a b r y := by unfold update; positivity
    refine ⟨up, (div_lt_one op).mpr (by unfold offspring; exact lt_add_of_pos_right _ (by positivity)), ?_⟩
    have eq : (1-update a b r y)/update a b r y = (1-y)/y*(fit b r (1-y)/fit a r y) := by
      unfold update
      field_simp
      unfold offspring
      ring
    rw [eq]
    exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀ fp hpos).mpr
      (mul_le_mul g f hpos.le hb.le)) (by positivity)
  have ind (n : ℕ) : let y := (update a b r)^[n] x; 0 < y ∧ y < 1 ∧ (1-y)/y ≤ (1-x)/x*c^n := by
    induction n with
    | zero => simpa using And.intro hx hy
    | succ n ih =>
      dsimp only
      rw [Function.iterate_succ_apply',pow_succ,← mul_assoc]
      obtain ⟨e,f,g⟩ := bound _ ih.1 ih.2.1
      exact ⟨e,f,g.trans (mul_le_mul_of_nonneg_right ih.2.2 hc.le)⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun n => norm_nonneg _)
    (g := fun n : ℕ => (1-x)/x*c^n)
  · intro n
    obtain ⟨p,q,e⟩ := ind n
    rw [Real.norm_eq_abs, abs_of_neg (sub_neg.mpr q), neg_sub]
    exact le_trans ((le_div_iff₀ p).mpr (mul_le_of_le_one_right (by linarith) q.le)) e
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hl).const_mul ((1-x)/x)

theorem trap :
    pureRate 8 (1/3) < 8+4 ∧ (4:ℝ) < 8*(1+1/3)/2 := by norm_num [pureRate]

end RotationContest
