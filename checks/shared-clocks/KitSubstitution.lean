import KitNeighbours

/-! Selection from the all-hoarding state. The work table is the table proved
from the packet recurrence in KitNeighbours.frame. The Markov and asymptotic
arguments and the scope of the finite calculations are in KIT_SUBSTITUTION.md. -/
namespace KitSubstitution
open KitNeighbours

def rule (x : ℕ) : Rule := (⟨x%8, Nat.mod_lt _ (by decide)⟩,
    ⟨x/8%8, Nat.mod_lt _ (by decide)⟩)

def score (x : ℕ) : ℤ :=
  (totalAt (rule x)).2 - 2*(totalAt (rule x)).1

def single (x i : ℕ) := x ^^^ (2^i)
def peaks : List ℕ := [27,30,43,46]
def onePeak (x : ℕ) : Bool :=
  (List.range 6).all fun i => decide (score (single x i) < score x)

-- The set of Hamming-one maxima and the unique global best rule.
set_option maxHeartbeats 2000000 in
theorem landscape :
    rule 46 = champ ∧ score 46 = 117 ∧
    ∀ x : Fin 64, onePeak x.val = peaks.contains x.val ∧
      (x.val = 46 ∨ score x.val < score 46) := by
  decide +kernel

def improves (x y : ℕ) : Bool :=
  decide (y < 64 ∧ score x + 3 ≤ score y ∧
      (totalAt (rule x)).1 - (totalAt (rule y)).1 ∈ Set.Icc (-60 : ℤ) 60)

def step (x : ℕ) : Bool :=
  (List.range 6).any (fun i => improves x (single x i)) ||
  (List.range 6).any (fun i =>
    (List.range i).any (fun j => improves x (single (single x i) j)))

set_option maxHeartbeats 2000000 in
theorem no_other_trap : ∀ x : Fin 64, step x.val = decide (x.val ≠ 46) := by
  decide +kernel

theorem exchange :
    single (single 27 0) 2 = 30 ∧ single (single 30 4) 5 = 46 ∧
    single (single 43 0) 2 = 46 ∧
    score 27 = 111 ∧ score 30 = 114 ∧ score 43 = 114 ∧
    (totalAt (rule 27)).1 = 120 ∧ (totalAt (rule 30)).1 = 120 ∧
    (totalAt (rule 43)).1 = 120 ∧ (totalAt (rule 46)).1 = 120 := by
  decide +kernel

def ret (s : ℕ) : ℤ := if s = 0 then 0 else if s = 1 then 29 else 30
def binary (s : ℕ) : ℤ := ↑(s%2)
def count (s : ℕ) : ℤ := binary s + binary (s/2)

def pieces (x : ℕ) : ℤ × ℤ :=
  let i := x%2 + 2*(x/4%2)
  let j := x/16
  let l := binary (x/2)
  let r := binary (x/8)
  (30*(l+r+count i+count j), 3*(30*l+29*r+ret i+ret j))

set_option maxHeartbeats 1200000 in
theorem factors : ∀ x : Fin 64, totalAt (rule x.val) = pieces x.val := by
  decide +kernel

-- Four directed edge fluxes coincide at stationarity. Their common sign
-- follows from the product around the cycle, not any one edge comparison.
theorem direction (a b c d A B C D w x y z j : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hw : 0 < w) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : A*B*C*D < a*b*c*d)
    (e₁ : w*a-x*A = j) (e₂ : x*b-y*B = j)
    (e₃ : y*c-z*C = j) (e₄ : z*d-w*D = j) : 0 < j := by
  by_contra! hneg
  have t₁ : w*a ≤ x*A := by linarith
  have t₂ : x*b ≤ y*B := by linarith
  have t₃ : y*c ≤ z*C := by linarith
  have t₄ : z*d ≤ w*D := by linarith
  have s₁ := mul_le_mul t₁ t₂ (mul_pos hx hb).le ((mul_pos hw ha).le.trans t₁)
  have s₂ := mul_le_mul t₃ t₄ (mul_pos hz hd).le ((mul_pos hy hc).le.trans t₃)
  have p := mul_le_mul s₁ s₂ (mul_pos (mul_pos hy hc) (mul_pos hz hd)).le
    ((mul_pos (mul_pos hw ha) (mul_pos hx hb)).le.trans s₁)
  apply (not_le.mpr (mul_lt_mul_of_pos_left h (mul_pos (mul_pos (mul_pos hw hx) hy) hz)))
  convert p using 1 <;> ring

theorem cycle (m : ℕ) (hm : 0 < m) :
    (2565*2649*2532*2622:ℕ)^m < (2619*2535*2652*2562:ℕ)^m :=
  Nat.pow_lt_pow_left (by decide) hm.ne'

-- A successful change on the first try in one of the two pairs.
def gain (j : ℚ) : ℚ := 1266*j/(2562*j+1296*1326)
theorem first_choices :
    gain 30 / (gain 30 + gain 27) = 55175/105046 ∧
    (gain 30 / (gain 30 + gain 27))^2 = 3044280625/11034662116 := by
  norm_num [gain]

-- An upward neighbouring step is uniformly possible, even on a long ring.
theorem uphill (c d j z h : ℝ)
    (hc : 1236 ≤ c) (hd : 0 < d) (hd' : d ≤ 1356)
    (hj : 3 ≤ j) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hh : h = 1 + 1296/c + (1296*d)/(j*c)*(1-z) + d*(1296+d)/(c*c)*z)
    (hp : 0 < h) : 1/480 < 1/h := by
  have cp : 0 < c := by linarith
  have jp : 0 < j := by linarith
  have a : 1296/c ≤ 2 := (div_le_iff₀ cp).mpr (by linarith)
  have b : (1296*d)/(j*c) ≤ 474 := by
    apply (div_le_iff₀ (mul_pos jp cp)).mpr
    linarith [mul_le_mul hj hc (by norm_num) jp.le]
  have e : d*(1296+d)/(c*c) ≤ 3 := by
    apply (div_le_iff₀ (mul_pos cp cp)).mpr
    nlinarith [mul_le_mul hc hc (by norm_num) cp.le,
      mul_le_mul hd' hd' hd.le (by norm_num)]
  apply one_div_lt_one_div_of_lt hp
  linarith [mul_le_mul_of_nonneg_right b (sub_nonneg.mpr hz'),
    mul_le_mul_of_nonneg_right e hz]

-- First-passage events, not the terminal configuration. A coupling may
-- fail at an intervening mark, including the absorbing update itself.
theorem deadline (p q : ℝ)
    (one : p ≤ 275884/1000000 + 262144*(3/(2*10^14))*983757 + 3/65536)
    (two : 994756/1000000 - 65536*(1/10^14)*1049012 - 2/65536 ≤ q) :
    p < 28/100 ∧ 994/1000 < q ∧ 714/1000 < q-p := by
  constructor
  · linarith
  constructor <;> linarith

theorem equal_errors :
    (3/(2*10^14) : ℚ) = (1/10^14)*(1/2*1+1/2*2) ∧
    (3/(2*10^14) : ℚ)*(2*65536*10^14) = 3*65536 ∧
    (1/10^14 : ℚ)*(2*65536*10^14) = 2*65536 := by
  norm_num

end KitSubstitution
