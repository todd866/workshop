import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Algebra for KIT_WEAVE.md. Multiplicities count the labelled moves.
The stochastic convergence, packet stocks and rule for group transmission
are described separately in the note. -/
namespace KitWeave
noncomputable section

inductive Shape where
  | distinct | highPair | lowPair | tie

open Shape

/-- Total forward tickets, maximum drift, minimum drift, all before normalisation. -/
def data : Shape → ℝ × ℝ × ℝ
  | distinct => (14, 1, 7)
  | highPair => (12, 4, 7)
  | lowPair => (10, 1, -2)
  | tie => (6, 6, -3)

def correctorDrift (a : Shape) : ℝ :=
  9*((data a).1-3) + 6*(data a).2.1 - 4*(data a).2.2

def tied : Shape → ℝ
  | tie => 1
  | _ => 0

theorem four_rows (a : Shape) : correctorDrift a = 77-2*tied a := by
  cases a <;> norm_num [correctorDrift, data, tied]

/-- The tie indicator loses nine tickets at a tie. Inflow is at most eight. -/
theorem compensated (a : Shape) (g : ℝ) (bound : g ≤ 8-17*tied a) :
    1293 ≤ 17*correctorDrift a - 2*g := by
  rw [four_rows]
  linarith

theorem spread_tax {lo mid hi : ℝ} (h : lo ≤ mid) (k : mid ≤ hi) :
    let avg := (lo+mid+hi)/3
    let D := 6*(hi-avg)+4*(avg-lo)
    0 ≤ D ∧ D ≤ 6*(hi-lo) ∧
      9*(lo+mid+hi)+6*hi-4*lo = 29*avg+D := by
  dsimp
  refine ⟨by linarith, by linarith, by ring⟩

theorem pair_drift (g : ℝ) :
    (2+2*g)+(6-8*g)/4 = 7/2 := by ring

theorem pair_budget {N S H G : ℝ} (raw : S = N-4*H)
    (adjusted : S + G/4 = 7/2*H) : 15*S = 7*N-2*G := by linarith

theorem trio_budget {N S H D : ℝ} (raw : S = N-6*H)
    (lower : 1293*H ≤ 493/3*S+17*D+2) (upper : 29/3*S+D ≤ 77*H)
    (hD : 0 ≤ D) :
    1293*N-102*D-12 ≤ 2279*S ∧ 135*S ≤ 77*N := by
  constructor <;> linarith

theorem strict_rows :
    let h₁ : ℝ := 20/67
    let h₂ : ℝ := 32/335
    1/3+2/3*h₁+1/3*h₂ = 189/335 ∧
    7/9+8/9*h₂-h₁ = 189/335 ∧
    3/5+1/5*h₁-h₂ = 189/335 := by norm_num

/-- Average net output per member, divided by the budget per member.
Here t is its square root. -/
theorem finite_pair {t S G : ℝ} (ht : 1000 ≤ t) (hG : 0 ≤ G) (hg : G ≤ 2*t)
    (eq : 15*S = 7*(2*t^2)-2*G) :
    7/15-1/5000 ≤ S/(2*t^2) ∧ S/(2*t^2) ≤ 7/15 := by
  have hp : 0 < 2*t^2 := by nlinarith
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> nlinarith [mul_nonneg (show 0 ≤ t by linarith) (sub_nonneg.mpr ht)]

theorem finite_trio {t S D : ℝ} (ht : 1000 ≤ t) (hd : D ≤ 20*t)
    (lo : 1293*(3*t^2)-102*D-12 ≤ 2279*S) (hi : 135*S ≤ 77*(3*t^2)) :
    1293/2279-1/3000 ≤ S/(3*t^2) ∧ S/(3*t^2) ≤ 77/135 := by
  have hp : 0 < 3*t^2 := by nlinarith
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> nlinarith [mul_nonneg (show 0 ≤ t by linarith) (sub_nonneg.mpr ht)]

def oldGain (p t c : ℝ) := t-p-c
def newGain (t c : ℝ) := t-1/3-2*c
def groupGain (p t c : ℝ) := 2*oldGain p t c + newGain t c

/-- Free leads give a surplus that a hard one-step cap loses.
A fixed transfer from the recruit can fund both incumbent losses. -/
theorem choice {p t h : ℝ} (p₀ : 7/15-1/5000 ≤ p) (p₁ : p ≤ 7/15)
    (t₀ : 1293/2279-1/3000 ≤ t) (t₁ : t ≤ 77/135) (cap : h ≤ 189/335) :
    let c : ℝ := 3/28
    0 < p-c-1/3 ∧ oldGain p t c < 0 ∧ 0 < newGain t c ∧
    0 < groupGain p t c ∧ groupGain p h c < 0 ∧
    0 < oldGain p t c + 1/120 ∧ 0 < newGain t c - 2/120 := by
  dsimp [groupGain, oldGain, newGain]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem expensive {p t : ℝ} (p₀ : 7/15-1/5000 ≤ p) (t₁ : t ≤ 77/135) :
    0 < p-1/8-1/3 ∧ oldGain p t (1/8) < 0 ∧ newGain t (1/8) < 0 := by
  unfold oldGain newGain
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Edge weights in [1-e,1+e] give a small bias after normalization. -/
theorem bias {p q e : ℝ} (he : e = 1/1000000)
    (hp : 1-e ≤ p) (hq : q ≤ 1+e) (lo : 1-e ≤ q) (hi : p ≤ 1+e) :
    |p/q-1| ≤ 1/100000 := by
  have h : 0 < q := by linarith
  rw [abs_le]
  constructor
  · have t : 1-1/100000 ≤ p/q := (le_div_iff₀ h).mpr (by linarith)
    linarith
  · have t : p/q ≤ 1+1/100000 := (div_le_iff₀ h).mpr (by linarith)
    linarith

theorem perturbed_pair {N S H G e : ℝ} (raw : |S-(N-4*H)| ≤ e)
    (adj : |S+G/4-7/2*H| ≤ 5/4*e) :
    |15*S-(7*N-2*G)| ≤ 17*e := by
  rw [abs_le] at raw adj ⊢
  constructor <;> linarith

theorem perturbed_three {N S H D e : ℝ} (raw : |S-(N-6*H)| ≤ e)
    (lower : 1293*H-257*e ≤ 493/3*S+17*D+2)
    (upper : 29/3*S+D ≤ 77*H+15*e) (hD : 0 ≤ D) :
    1293*N-102*D-12-2835*e ≤ 2279*S ∧ 135*S ≤ 77*N+167*e := by
  rw [abs_le] at raw
  constructor <;> linarith

/-- Payoffs compared by inherited role. r is the pooled fraction. -/
def pooled (a b r : ℝ) := r*((2*a+b)/3) + (1-r)*a

theorem propagation (a b r : ℝ) :
    pooled a b r = a+r*(b-a)/3 := by unfold pooled; ring

theorem robust_choice {p t h : ℝ} (p₀ : 7/15-1/1500 ≤ p) (p₁ : p ≤ 7/15+1/50000)
    (t₀ : 1293/2279-1/800 ≤ t) (t₁ : t ≤ 77/135+1/50000)
    (cap : h ≤ 189/335+1/50000) :
    let c : ℝ := 3/28
    let a := oldGain p t c
    let b := newGain t c
    a < 0 ∧ 0 < pooled a b (9/10) ∧ 0 < groupGain p t c ∧
    groupGain p h c < 0 ∧ 0 < a + 1/120 ∧ 0 < b - 2/120 := by
  dsimp [groupGain, pooled, oldGain, newGain]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- For the exponential of any positive pair gap and its reciprocal.
The triples list outward, inward and total multiplicities. -/
theorem gap_drift (x y A B Z : ℝ) (hx : 0 ≤ x) (ht : y ≤ 3/4)
    (row : (A=3 ∧ B=5 ∧ Z=8) ∨ (A=3 ∧ B=5 ∧ Z=13) ∨
      (A=3 ∧ B=9 ∧ Z=15) ∨ (A=3 ∧ B=9 ∧ Z=17) ∨ (A=3 ∧ B=5 ∧ Z=17) ∨ (A=5 ∧ B=9 ∧ Z=17)) :
    ((A/3-B/4)*x+(B/3-A/4)*y)/Z + (x+y)/100000 ≤
      -(x+y)/80 + 1/8 := by
  rcases row with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> linarith

theorem gap_step {g g' : ℝ} (h : g ≤ 10) (hd : g'-g ≤ -g/80+1/8) :
    g' ≤ 10 := by linarith

theorem small_mean {x : ℝ} (h : (4/3:ℝ)^9 ≤ x) (hu : x ≤ 10) : False := by
  norm_num at h
  linarith

theorem pair_error {s g : ℝ} (hg : 0 ≤ g) (small : g ≤ 9/2000)
    (h : |15*s-(7-2*g)| ≤ 17/100000) :
    7/15-1/1500 ≤ s ∧ s ≤ 7/15+1/50000 := by
  rw [abs_le] at h
  constructor <;> linarith

theorem trio_error {s d k : ℝ} (small : d ≤ 81/3000) (hk : k ≤ 1/3000)
    (lo : 1293-102*d-12*k-2835/100000 ≤ 2279*s)
    (hi : 135*s ≤ 77+167/100000) :
    1293/2279-1/800 ≤ s ∧ s ≤ 77/135+1/50000 := by
  constructor <;> linarith

theorem start_up_margin {p t h : ℝ} (hp : |p| ≤ 2000/1000000000)
    (ht : |t| ≤ 3000/1000000000) (hh : |h| ≤ 3000/1000000000) :
    |3*t-2*p| < 24/1000000 ∧ |3*h-2*p| < 24/1000000 ∧
    |t-h| < 24/1000000 := by
  rw [abs_le] at hp ht hh
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith

section Ticket
variable {I : Type} [Fintype I]

def higher (x : I → ℤ) (i : I) : Finset I :=
  Finset.univ.filter (fun j => x i < x j)

def tickets (x : I → ℤ) (i : I) : ℕ := 2*2^(higher x i).card

theorem strict_rank {x : I → ℤ} {i j : I} (h : x i < x j) :
    tickets x j + 2 ≤ tickets x i := by
  have hs : higher x j ⊂ higher x i := by
    constructor
    · intro k hk
      simp only [higher, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact h.trans hk
    · intro bad
      have ht := bad (show j ∈ higher x i by simp [higher, h])
      simp [higher] at ht
  have hc := Finset.card_lt_card hs
  have hl := Nat.pow_le_pow_right (by decide : 0 < 2) hc
  rw [pow_succ] at hl
  unfold tickets
  have z : 0 < 2^(higher x j).card := Nat.pow_pos (by decide)
  omega

theorem monotone_at_contact {x y : I → ℤ} {d : ℤ} (h : ∀ j, x j+d ≤ y j)
    {i : I} (eq : x i+d = y i) : tickets x i ≤ tickets y i := by
  have hs : higher x i ⊆ higher y i := by
    intro j hj
    simp only [higher, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have := h j
    omega
  exact Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_right (by decide) (Finset.card_le_card hs))

theorem at_top {x : I → ℤ} {i : I} (h : ∀ j, x j ≤ x i) : tickets x i = 2 := by
  have hs : higher x i = ∅ := by
    ext j
    simp [higher, not_lt.mpr (h j)]
  simp [tickets, hs]

theorem up_preserves {x y : I → ℤ} {d : ℤ} (h : ∀ j, x j+d ≤ y j)
    (i : I) (k extra : ℕ) :
    x i + (if k < tickets x i then 1 else 0) + d ≤
      y i + (if k < tickets y i + extra then 1 else 0) := by
  have a := h i
  by_cases he : x i+d = y i
  · have := monotone_at_contact h he
    split_ifs <;> omega
  · split_ifs <;> omega

theorem score_order {a b : ℝ} (ha : 0 < a) (h : a < b) :
    a/(a+2) < b/(b+2) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem merge_step {i j : ℤ} (h : i ≤ j) :
    i*(i-1) + j*(j-1) + 2 ≤ (i-1)*(i-2) + (j+1)*j := by nlinarith

end Ticket
end
end KitWeave
