import Unification.PrimeTorusBridges
import Mathlib.Tactic

noncomputable section
namespace AdSPrime
open Unification.PrimeTorusBridges

variable {ι : Type*} [Fintype ι]

def rate (p : ι → ℕ) (v : ι → ℚ) : ℝ :=
  ∑ i, v i • primeFrequencies p 1 i

theorem uniqueRate {p : ι → ℕ} (hp : Function.Injective p) (hprime : ∀ i, (p i).Prime)
    {a b : ι → ℚ} (h : rate p a = rate p b) : a = b := by
  have e := primeFrequencies_independent hp hprime (one_ne_zero : (1:ℝ) ≠ 0)
  rw [Fintype.linearIndependent_iff] at e
  funext i
  apply sub_eq_zero.mp
  apply e (fun j => a j - b j) _ i
  simp only [sub_smul, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr h

def label (v w : ι → ℚ) (k : ℕ) (s : ℚ) : ι → ℚ :=
  fun i => ((k:ℚ)+2)*v i + s*k*w i

theorem ladder (p : ι → ℕ) (v w : ι → ℚ) (k : ℕ) (s : ℚ) :
    rate p (label v w k s) = ((k:ℝ)+2)*rate p v + (s:ℝ)*k*rate p w := by
  simp only [rate, label, Rat.smul_def, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_ofNat, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem forced {p : ι → ℕ} (hp : Function.Injective p) (hprime : ∀ i, (p i).Prime)
    (v w a : ι → ℚ) (k : ℕ) (s : ℚ)
    (h : rate p a = ((k:ℝ)+2)*rate p v + (s:ℝ)*k*rate p w) :
    a = label v w k s := uniqueRate hp hprime (h.trans (ladder p v w k s).symm)

omit [Fintype ι] in
theorem invisible {v w : ι → ℚ} {i : ι}
    (hv : v i = 0) (hw : w i = 0) (k : ℕ) (s : ℚ) :
    label v w k s i = 0 := by simp [label,hv,hw]

omit [Fintype ι] in
theorem both (v w : ι → ℚ) (i : ι) :
    (label v w 1 1 i + label v w 1 (-1) i)/6 = v i ∧
    (label v w 1 1 i - label v w 1 (-1) i)/2 = w i := by
  simp only [label, Nat.cast_one]
  constructor <;> ring

theorem folded (t a : ℂ) (k : ℕ) :
    t^(k+2)*a^k = t^2*(t*a)^k := by rw [mul_pow,pow_add]; ring

theorem rankOne (p : ι → ℕ) (v : ι → ℚ) (k : ℕ) :
    rate p (label v 0 k 1) = ((k:ℝ)+2)*rate p v := by
  rw [ladder]
  simp [rate]

def rot (x : ℝ) : ℂ := Complex.exp (x*Complex.I)

theorem turn (x y : ℝ) : rot (x+y) = rot x * rot y := by
  simp [rot, add_mul, Complex.exp_add]

theorem unit (x : ℝ) : ‖rot x‖ = 1 := by simp [rot]

theorem undo (x : ℝ) (a : ℂ) : rot (-x)*(rot x*a) = a := by
  rw [← mul_assoc, ← turn, neg_add_cancel]
  simp [rot]

theorem beat (x y : ℝ) : rot x / rot y = rot (x-y) := by
  simp [rot, sub_mul, Complex.exp_sub]

theorem harmonic (x : ℝ) (k : ℕ) : rot x ^ k = rot (k*x) := by
  simp [rot, ← Complex.exp_nat_mul, mul_assoc]

theorem retained (x : ℝ) (a : ℂ) : ‖rot x*a‖ = ‖a‖ := by rw [norm_mul,unit,one_mul]

theorem transport (k : ℕ) (x y phase drift : ℝ) (a : ℂ) :
    (‖rot drift*a‖ : ℂ)*(rot x / rot y)^(k+2)*rot phase^k =
    (‖a‖ : ℂ)*rot (((k:ℝ)+2)*(x-y)+k*phase) := by
  rw [retained,beat,harmonic,harmonic,turn,Nat.cast_add,Nat.cast_ofNat,mul_assoc]

theorem period (k : ℕ) (t : ℝ) : rot (t+2*Real.pi)^(k+2) = rot t^(k+2) := by
  rw [turn]
  simp [rot, Complex.exp_two_pi_mul_I]

def amplitude (a b c d : ℂ) : ℂ :=
  (‖a‖-‖b‖ : ℝ) + Complex.I * ((‖c‖-‖d‖ : ℝ) : ℂ)

theorem unchanged (a b c d : ℂ) (x y u v : ℝ) :
    amplitude (rot x*a) (rot y*b) (rot u*c) (rot v*d) = amplitude a b c d := by
  simp only [amplitude,retained]

def pos (x : ℝ) : ℂ := (max x 0 : ℝ)
def neg (x : ℝ) : ℂ := (max (-x) 0 : ℝ)

theorem components (x : ℝ) :
    ‖pos x‖ - ‖neg x‖ = x ∧ ‖pos x‖^2 + ‖neg x‖^2 = x^2 := by
  simp only [pos,neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (le_max_right x 0),abs_of_nonneg (le_max_right (-x) 0)]
  rcases le_total x 0 with h|h
  · rw [max_eq_right h,max_eq_left (by linarith : 0 ≤ -x)]
    constructor <;> ring
  · rw [max_eq_left h,max_eq_right (by linarith : -x ≤ 0)]
    constructor <;> ring

theorem onto (z : ℂ) :
    amplitude (pos z.re) (neg z.re) (pos z.im) (neg z.im) = z ∧
    ‖pos z.re‖^2 + ‖neg z.re‖^2 + (‖pos z.im‖^2 + ‖neg z.im‖^2) = ‖z‖^2 := by
  rw [amplitude, (components _).1, (components _).1,
    (components _).2, (components _).2, Complex.sq_norm, Complex.normSq_apply]
  constructor
  · rw [mul_comm, Complex.re_add_im]
  · ring

theorem record (k : ℕ) (a b c d : ℂ) (i j l m x y phase : ℝ) :
    amplitude (rot i*a) (rot j*b) (rot l*c) (rot m*d) *
      (rot x / rot y)^(k+2)*rot phase^k =
    amplitude a b c d * rot (((k:ℝ)+2)*(x-y)+k*phase) := by
  rw [unchanged,beat,harmonic,harmonic,turn,Nat.cast_add,Nat.cast_ofNat,mul_assoc]

end AdSPrime
