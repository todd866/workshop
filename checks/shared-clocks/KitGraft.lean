import Mathlib

/-! A local edge can join two histories. The offspring laws below are
supplied by the finite triangle enumeration in kit_graft.py. -/
namespace KitGraft

section Merge
variable {C A B : Type}

-- An event is either common to the two histories or private to one.
def shared : List (C ⊕ A) → List C
  | [] => []
  | .inl c :: xs => c :: shared xs
  | .inr _ :: xs => shared xs

inductive Weave : List (C ⊕ A) → List (C ⊕ B) → Prop
  | nil : Weave [] []
  | both {x y} (c : C) : Weave x y → Weave (.inl c :: x) (.inl c :: y)
  | left {x y} (a : A) : Weave x y → Weave (.inr a :: x) y
  | right {x y} (b : B) : Weave x y → Weave x (.inr b :: y)

theorem compatible {x : List (C ⊕ A)} {y : List (C ⊕ B)} :
    Weave x y ↔ shared x = shared y := by
  constructor
  · intro w
    induction w with
    | nil => rfl
    | both _ _ ih => simp only [shared, ih]
    | left _ _ ih | right _ _ ih => exact ih
  · induction x generalizing y with
    | nil =>
      induction y with
      | nil => exact fun _ => .nil
      | cons b y ih =>
        cases b with
        | inl c => simp [shared]
        | inr b => exact fun eq => .right b (ih eq)
    | cons a x ih =>
      cases a with
      | inr a => exact fun eq => .left a (ih eq)
      | inl c =>
        induction y with
        | nil => simp [shared]
        | cons b y iy =>
          cases b with
          | inr b => exact fun eq => .right b (iy eq)
          | inl d =>
            simp only [shared, List.cons.injEq]
            rintro ⟨rfl,h⟩
            exact .both _ (ih h)

-- A blank is not required for an overwrite if the displaced symbol is
-- placed in the register that supplied the replacement. Copying the
-- donated symbol into that register first requires a prepared slot.
theorem swap_back (x : A × A) : x.swap.swap = x := by rfl

end Merge

-- Four classes of cursor states at birth for five offers. Matrix
-- entries are mean counts with denominator 32. Components count
-- expected live links in one generation of the family tree.
def mass (a b c d : ℝ) := 48*a + 36*b + 31*c + 36*d

theorem five_step (a b c d : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    mass ((10*a+14*b+12*c+14*d)/32) ((15*a+3*b+3*c+4*d)/32)
      ((5*a+6*b+4*c+5*d)/32) ((10*a+5*b+5*c+5*d)/32)
      ≤ (1535/1536) * mass a b c d := by
  unfold mass
  linarith

theorem five_depth (w p : ℕ → ℝ) (h : ∀ n, 31 * p n ≤ w n)
    (step : ∀ n, w (n+1) ≤ 1535/1536 * w n) (n : ℕ) :
    p n ≤ (1535/1536)^n * (w 0 / 31) := by
  have hw : w n ≤ (1535/1536)^n * w 0 := by
    induction n with
    | zero => simp
    | succ i ih =>
      rw [pow_succ]
      linarith [step i]
  linarith [h n]

theorem five_limit (w p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n)
    (h : ∀ n, 31 * p n ≤ w n) (step : ∀ n, w (n+1) ≤ 1535/1536 * w n) :
    Filter.Tendsto p Filter.atTop (nhds 0) := by
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1535/1536 by norm_num) (by norm_num)).mul_const (w 0 / 31)
  rw [zero_mul] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim hp
    (five_depth w p h step)

-- Pair dependence is kept in the two generating functions. The inner
-- products below express independence only between distinct offers.
def eqLoss (x y : ℚ) := ((28 + x^2 + 3*y^2)/32)^6
def mixLoss (x y : ℚ) := ((7+x*y)/8)^2 * ((15+x*y)/16)^4
def loss : ℕ → ℚ × ℚ
  | 0 => (0,0)
  | n+1 => (eqLoss (loss n).1 (loss n).2, mixLoss (loss n).1 (loss n).2)

def e : ℚ := 78808/100000
def u : ℚ := 843335/1000000

theorem box (x y : ℚ) (hx : x ∈ Set.Icc 0 e) (hy : y ∈ Set.Icc 0 u) :
    eqLoss x y ∈ Set.Icc 0 e ∧ mixLoss x y ∈ Set.Icc 0 u := by
  rcases hx with ⟨hx,hX⟩
  rcases hy with ⟨hy,hY⟩
  have he : 0 ≤ e := by norm_num [e]
  have hu : 0 ≤ u := by norm_num [u]
  refine ⟨⟨by unfold eqLoss; positivity, ?_⟩, ⟨by unfold mixLoss; positivity, ?_⟩⟩
  · calc
      eqLoss x y ≤ eqLoss e u := by unfold eqLoss; gcongr
      _ ≤ e := by norm_num [e,u,eqLoss]
  · calc
      mixLoss x y ≤ mixLoss e u := by unfold mixLoss; gcongr
      _ ≤ u := by norm_num [e,u,mixLoss]

theorem six_depth (n : ℕ) :
    (loss n).1 ∈ Set.Icc 0 e ∧ (loss n).2 ∈ Set.Icc 0 u := by
  induction n with
  | zero => norm_num [loss,e,u]
  | succ n ih => exact box _ _ ih.1 ih.2

theorem from_random_triangle (n : ℕ) :
    (626:ℚ)/10000 <
      6/512 * (1-(loss n).1^3) + 66/512 * (1-(loss n).1*(loss n).2^2) := by
  obtain ⟨⟨hx,hX⟩,⟨hy,hY⟩⟩ := six_depth n
  have he : 0 ≤ e := hx.trans hX
  have a : (loss n).1^3 ≤ e^3 := by gcongr
  have b : (loss n).1*(loss n).2^2 ≤ e*u^2 := by gcongr
  have c : (626:ℚ)/10000 < 6/512*(1-e^3) + 66/512*(1-e*u^2) := by norm_num [e,u]
  linarith

end KitGraft
