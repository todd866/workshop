import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The soft pair's finite expected receipts, including bounded feedback.
An opportunity here means one actual nearest-neighbour packet transfer.
The reader may choose any allowed row at each state and horizon. -/
namespace KitFlex
noncomputable section

structure Row where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ha : 999 ≤ a ∧ a ≤ 1001
  hb : 999 ≤ b ∧ b ≤ 1001
  hc : 999 ≤ c ∧ c ≤ 1001
  hd : 999 ≤ d ∧ d ≤ 1001

-- In order, advance and retract the first output, then the second.
def L (x y : ℤ) : ℝ := if x < y then 40 else 5
def R (x y : ℤ) : ℝ := if y < x then 8 else 1

def raw (w : Row) (x y : ℤ) (a b c d : ℝ) : ℝ :=
  L x y * w.a * a + w.b * b + R x y * w.c * c + 2 * w.d * d

def mass (w : Row) (x y : ℤ) := raw w x y 1 1 1 1

theorem positive (w : Row) (x y : ℤ) :
    0 < L x y * w.a ∧ 0 < w.b ∧ 0 < R x y * w.c ∧ 0 < 2*w.d := by
  have a := w.ha.1
  have b := w.hb.1
  have c := w.hc.1
  have d := w.hd.1
  unfold L R
  split_ifs <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem mass_pos (w : Row) (x y : ℤ) : 0 < mass w x y := by
  obtain ⟨a,b,c,d⟩ := positive w x y
  unfold mass raw
  linarith

def z (x y : ℤ) : ℤ := if y ≤ x then 80*x + 48*y else 45*x + 83*y

def dz (w : Row) (x y : ℤ) : ℝ :=
  raw w x y (↑(z (x+1) y - z x y)) (↑(z (x-1) y - z x y))
    (↑(z x (y+1) - z x y)) (↑(z x (y-1) - z x y))

theorem drift (w : Row) (x y : ℤ) :
    151 * mass w x y ≤ 4 * dz w x y ∧ 4 * dz w x y ≤ 153 * mass w x y := by
  have ⟨ha,ha'⟩ := w.ha
  have ⟨hb,hb'⟩ := w.hb
  have ⟨hc,hc'⟩ := w.hc
  have ⟨hd,hd'⟩ := w.hd
  unfold dz mass raw L R
  rcases lt_trichotomy x y with h|h|h
  · rw [ite_eq_left h, ite_eq_right (not_lt_of_ge h.le)]
    rw [show z (x+1) y - z x y = 45 by unfold z; split_ifs <;> omega,
        show z (x-1) y - z x y = -45 by unfold z; split_ifs <;> omega,
        show z x (y+1) - z x y = 83 by unfold z; split_ifs <;> omega,
        show z x (y-1) - z x y = -83 by unfold z; split_ifs <;> omega]
    norm_num
    constructor <;> linarith
  · rw [ite_eq_right (show ¬ x < y by omega), ite_eq_right (show ¬ y < x by omega)]
    rw [show z (x+1) y - z x y = 80 by unfold z; split_ifs <;> omega,
        show z (x-1) y - z x y = -45 by unfold z; split_ifs <;> omega,
        show z x (y+1) - z x y = 83 by unfold z; split_ifs <;> omega,
        show z x (y-1) - z x y = -48 by unfold z; split_ifs <;> omega]
    norm_num
    constructor <;> linarith
  · rw [ite_eq_right (not_lt_of_ge h.le), ite_eq_left h]
    rw [show z (x+1) y - z x y = 80 by unfold z; split_ifs <;> omega,
        show z (x-1) y - z x y = -80 by unfold z; split_ifs <;> omega,
        show z x (y+1) - z x y = 48 by unfold z; split_ifs <;> omega,
        show z x (y-1) - z x y = -48 by unfold z; split_ifs <;> omega]
    norm_num
    constructor <;> linarith

def sq (x y : ℤ) : ℝ := ((x : ℝ) - (y : ℝ))^2

theorem gap_drift (w : Row) (x y : ℤ) :
    raw w x y (sq (x+1) y) (sq (x-1) y) (sq x (y+1)) (sq x (y-1))
      ≤ mass w x y * (sq x y + 1) := by
  have ⟨ha,ha'⟩ := w.ha
  have ⟨hb,hb'⟩ := w.hb
  have ⟨hc,hc'⟩ := w.hc
  have ⟨hd,hd'⟩ := w.hd
  have aux : ((x : ℝ) - (y : ℝ)) * (L x y*w.a - w.b - R x y*w.c + 2*w.d) ≤ 0 := by
    unfold L R
    rcases lt_trichotomy x y with h|h|h
    · rw [ite_eq_left h, ite_eq_right (not_lt_of_ge h.le)]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast h.le)) (by linarith)
    · rw [h, sub_self, zero_mul]
    · rw [ite_eq_right (not_lt_of_ge h.le), ite_eq_left h]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by exact_mod_cast h.le)) (by linarith)
  unfold sq raw mass
  unfold raw
  push_cast
  linarith only [aux]

def val (e : ℝ) (x y : ℤ) := 6 * e * (z x y : ℝ) + sq x y + 62001

theorem terminal (e : ℝ) (he : e = 1 ∨ e = -1) (x y : ℤ) (F : ℤ → ℤ → ℝ)
    (hf : F x y = x ∨ F x y = y) : 768 * e * F x y ≤ val e x y := by
  have h : -83 * |(x:ℝ)-y| ≤ (z x y:ℝ) - 128*F x y ∧
      (z x y:ℝ) - 128*F x y ≤ 83 * |(x:ℝ)-y| := by
    have a := le_abs_self ((x:ℝ)-y)
    have b := neg_le_abs ((x:ℝ)-y)
    unfold z
    rcases hf with h|h <;> rw [h] <;> split <;> push_cast <;> constructor <;> linarith
  have g := sq_nonneg (|(x:ℝ)-y| - 249)
  have r := sq_abs ((x:ℝ)-y)
  unfold val sq
  rcases he with h'|h' <;> rw [h'] <;> linarith [h.1,h.2]

theorem supersolution (w : Row) (e : ℝ) (he : e = 1 ∨ e = -1) (x y : ℤ) (k : ℝ) :
    raw w x y (val e (x+1) y + k) (val e (x-1) y + k)
      (val e x (y+1) + k) (val e x (y-1) + k)
    ≤ mass w x y * (val e x y + k + 228*e + 5/2) := by
  have ⟨a,b⟩ := drift w x y
  have c := gap_drift w x y
  unfold val
  unfold dz at a b
  unfold mass at a b c ⊢
  unfold raw at a b c ⊢
  push_cast at a b
  rcases he with h|h <;> rw [h] <;> linarith only [a,b,c]

abbrev Policy := ℕ → ℤ → ℤ → Row
abbrev Pay := ℤ → ℤ → ℝ

def receipt (g : Policy) (F : Pay) : ℕ → Pay
  | 0 => F
  | n+1 => fun x y =>
    let w := g n x y
    let V := receipt g F n
    raw w x y (V (x+1) y) (V (x-1) y) (V x (y+1)) (V x (y-1)) / mass w x y

theorem compare (w : Row) (x y : ℤ) (V U : Pay) (r K : ℝ)
    (h : ∀ i j, r * V i j ≤ U i j)
    (hs : raw w x y (U (x+1) y) (U (x-1) y) (U x (y+1)) (U x (y-1))
       ≤ mass w x y * K) :
    r * (raw w x y (V (x+1) y) (V (x-1) y) (V x (y+1)) (V x (y-1)) / mass w x y)
      ≤ K := by
  obtain ⟨a,b,c,d⟩ := positive w x y
  rw [← mul_div_assoc, div_le_iff₀ (mass_pos w x y), mul_comm K]
  apply le_trans _ hs
  unfold raw
  linarith only [mul_le_mul_of_nonneg_left (h (x+1) y) a.le,
    mul_le_mul_of_nonneg_left (h (x-1) y) b.le,
    mul_le_mul_of_nonneg_left (h x (y+1)) c.le,
    mul_le_mul_of_nonneg_left (h x (y-1)) d.le]

theorem horizon (g : Policy) (F : Pay) (hf : ∀ x y, F x y = x ∨ F x y = y)
    (e : ℝ) (he : e = 1 ∨ e = -1) (n : ℕ) (x y : ℤ) :
    768*e*receipt g F n x y ≤ val e x y + n*(228*e+5/2) := by
  induction n generalizing x y with
  | zero => simpa [receipt] using terminal e he x y F (hf x y)
  | succ n ih =>
    rw [receipt]
    refine compare (g n x y) x y (receipt g F n)
      (fun i j => val e i j + n*(228*e+5/2)) _ _ ih ?_
    have s := supersolution (g n x y) e he x y (n*(228*e+5/2))
    push_cast
    exact le_trans s (le_of_eq (by ring))

def Close (x r t : ℝ) := r - t ≤ x ∧ x ≤ r + t

theorem finite_receipt (g : Policy) (F : Pay) (hf : ∀ x y, F x y = x ∨ F x y = y)
    (n : ℕ) (hn : 65536 ≤ n) :
    Close (receipt g F n 0 0 / n) (19/64) (1/200) := by
  have a := horizon g F hf 1 (.inl rfl) n 0 0
  have b := horizon g F hf (-1) (.inr rfl) n 0 0
  norm_num [val, sq, z] at a b
  have h : (65536:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := by linarith
  unfold Close
  rw [le_div_iff₀ pos, div_le_iff₀ pos]
  constructor <;> linarith


-- The independent alternative sees the same row as a tie everywhere.
def solo (g : Policy) (F : Pay) : ℕ → Pay
  | 0 => F
  | n+1 => fun x y =>
    let w := g n x y
    let V := solo g F n
    raw w 0 0 (V (x+1) y) (V (x-1) y) (V x (y+1)) (V x (y-1)) / mass w 0 0

theorem solo_step (w : Row) (F : Pay) (b : ℝ)
    (hf : (F = fun (i _ : ℤ) => (i : ℝ)) ∧ b = 4/9 ∨ (F = fun (_ j : ℤ) => (j : ℝ)) ∧ b = -1/9)
    (x y : ℤ) (k e : ℝ) (he : e = 1 ∨ e = -1) :
    raw w 0 0 (e*F (x+1) y+k) (e*F (x-1) y+k) (e*F x (y+1)+k) (e*F x (y-1)+k)
      ≤ mass w 0 0 * (e*F x y + k + e*b + 1/400) := by
  have ⟨ha,ha'⟩ := w.ha
  have ⟨hb,hb'⟩ := w.hb
  have ⟨hc,hc'⟩ := w.hc
  have ⟨hd,hd'⟩ := w.hd
  rcases hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he with rfl|rfl <;>
    norm_num [mass,raw,L,R] <;> linarith

theorem solo_horizon (g : Policy) (F : Pay) (b : ℝ)
    (hf : (F = fun (i _ : ℤ) => (i : ℝ)) ∧ b = 4/9 ∨ (F = fun (_ j : ℤ) => (j : ℝ)) ∧ b = -1/9)
    (e : ℝ) (he : e = 1 ∨ e = -1) (n : ℕ) (x y : ℤ) :
    e*solo g F n x y ≤ e*F x y + n*(e*b+1/400) := by
  induction n generalizing x y with
  | zero => simp [solo]
  | succ n ih =>
    rw [solo]
    let w := g n x y
    let k : ℝ := n*(e*b+1/400)
    have h := solo_step w F b hf x y k e he
    rw [← mul_div_assoc, div_le_iff₀ (mass_pos w 0 0), mul_comm _ (mass w 0 0)]
    obtain ⟨a,b',c,d⟩ := positive w 0 0
    have i := mul_le_mul_of_nonneg_left (ih (x+1) y) a.le
    have j := mul_le_mul_of_nonneg_left (ih (x-1) y) b'.le
    have l := mul_le_mul_of_nonneg_left (ih x (y+1)) c.le
    have m := mul_le_mul_of_nonneg_left (ih x (y-1)) d.le
    unfold raw at h ⊢
    unfold k at h
    push_cast
    linarith only [i,j,l,m,h]

-- A rigid pair returns to a tie in two steps. At each possible intermediate
-- state only two moves survive. The rows may all be different.
structure Cycle where
  t : Row
  u : Row
  v : Row
  s : Row
  r : Row

def win (c : Cycle) :=
  (5*c.t.a*(8*c.u.c/(c.u.b+8*c.u.c)) + c.t.c*(40*c.s.a/(40*c.s.a+2*c.s.d))) /
    mass c.t 0 0
def lose (c : Cycle) :=
  (c.t.b*(2*c.v.d/(40*c.v.a+2*c.v.d)) + 2*c.t.d*(c.r.b/(c.r.b+8*c.r.c))) /
    mass c.t 0 0

theorem returns (w : Row) :
    Close (8*w.c/(w.b+8*w.c)) (8/9) (1/1000) ∧
    Close (40*w.a/(40*w.a+2*w.d)) (40/42) (1/1000) ∧
    Close (2*w.d/(40*w.a+2*w.d)) (2/42) (1/1000) ∧
    Close (w.b/(w.b+8*w.c)) (1/9) (1/1000) := by
  have ⟨ha,ha'⟩ := w.ha
  have ⟨hb,hb'⟩ := w.hb
  have ⟨hc,hc'⟩ := w.hc
  have ⟨hd,hd'⟩ := w.hd
  have p : 0 < w.b + 8*w.c := by linarith
  have q : 0 < 40*w.a + 2*w.d := by linarith
  unfold Close
  simp only [div_le_iff₀ p, le_div_iff₀ p, div_le_iff₀ q, le_div_iff₀ q]
  repeat' apply And.intro
  all_goals linarith

theorem weighted (w t x : ℝ) (hw : 999 ≤ w ∧ w ≤ 1001) (ht : 0 ≤ t)
    (hx : Close x t (1/1000)) :
    999*(t-1/1000) - 1/500 ≤ w*x ∧ w*x ≤ 1001*(t+1/1000) := by
  have h := mul_le_mul_of_nonneg_left hx.1 (show 0 ≤ w by linarith [hw.1])
  have h' := mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ w by linarith [hw.1])
  constructor <;> nlinarith [hw.1, hw.2]

theorem cycle_bounds (c : Cycle) :
    0 ≤ win c ∧ 0 ≤ lose c ∧ win c + lose c ≤ 1 ∧
    Close (win c - lose c) (323/567) (1/200) := by
  have ⟨ha,ha'⟩ := c.t.ha
  have ⟨hb,hb'⟩ := c.t.hb
  have ⟨hc,hc'⟩ := c.t.hc
  have ⟨hd,hd'⟩ := c.t.hd
  obtain ⟨a,a'⟩ := weighted _ _ _ c.t.ha (by norm_num) (returns c.u).1
  obtain ⟨b,b'⟩ := weighted _ _ _ c.t.hb (by norm_num) (returns c.v).2.2.1
  obtain ⟨d,d'⟩ := weighted _ _ _ c.t.hd (by norm_num) (returns c.r).2.2.2
  obtain ⟨e,e'⟩ := weighted _ _ _ c.t.hc (by norm_num) (returns c.s).2.1
  have h := mass_pos c.t 0 0
  unfold win lose Close
  rw [← add_div, ← sub_div, le_div_iff₀ h, le_div_iff₀ h, div_le_iff₀ h,
      le_div_iff₀ h, div_le_iff₀ h]
  norm_num [mass,raw,L,R]
  repeat' apply And.intro
  all_goals linarith

def rigid (g : ℕ → ℤ → Cycle) : ℕ → ℤ → ℝ
  | 0 => fun x => x
  | n+1 => fun x =>
    let c := g n x
    let V := rigid g n
    win c * V (x+1) + lose c * V (x-1) + (1-win c-lose c) * V x

theorem rigid_horizon (g : ℕ → ℤ → Cycle) (n : ℕ) (x : ℤ) :
    Close (rigid g n x) (x+n*(323/567:ℝ)) (n/200) := by
  induction n generalizing x with
  | zero => simp [rigid, Close]
  | succ n ih =>
    let c := g n x
    obtain ⟨hw,hl,hs,hm,hp⟩ := cycle_bounds c
    have hz : 0 ≤ 1-win c-lose c := by linarith
    have u := ih (x+1)
    have v := ih (x-1)
    have q := ih x
    have a := mul_le_mul_of_nonneg_left u.1 hw
    have b := mul_le_mul_of_nonneg_left v.1 hl
    have d := mul_le_mul_of_nonneg_left q.1 hz
    have e := mul_le_mul_of_nonneg_left u.2 hw
    have f := mul_le_mul_of_nonneg_left v.2 hl
    have j := mul_le_mul_of_nonneg_left q.2 hz
    unfold Close
    rw [rigid]
    push_cast at a b e f ⊢
    constructor
    · linarith only [a,b,d,hm]
    · linarith only [e,f,j,hp]

theorem contest (x y a b h k : ℝ) (hx : Close x (19/64) (1/200))
    (hy : Close y (19/64) (1/200)) (ha : Close a (4/9) (1/400))
    (hb : Close b (-1/9) (1/400)) (hh : Close h (323/1134) (1/400))
    (hk : Close k (323/1134) (1/400)) :
    x < a ∧ b < 0 ∧ 0 < y ∧ h < x ∧ k < y ∧
    0 < (x-a)+(y-b)/2 ∧ (x-a)+(y-b)/3 < 0 := by
  unfold Close at *
  rcases hx with ⟨_,_⟩
  rcases hy with ⟨_,_⟩
  rcases ha with ⟨_,_⟩
  rcases hb with ⟨_,_⟩
  rcases hh with ⟨_,_⟩
  rcases hk with ⟨_,_⟩
  repeat' apply And.intro
  all_goals linarith

def first : Pay := fun i _ => i
def second : Pay := fun _ j => j

theorem solo_bound (g : Policy) (F : Pay) (b : ℝ)
    (hf : F = first ∧ b = 4/9 ∨ F = second ∧ b = -1/9)
    (n : ℕ) (hn : 0 < n) :
    Close (solo g F n 0 0 / n) b (1/400) := by
  have a := solo_horizon g F b hf 1 (.inl rfl) n 0 0
  have q := solo_horizon g F b hf (-1) (.inr rfl) n 0 0
  have h : F 0 0 = 0 := by
    rcases hf with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [first,second]
  have p : (0:ℝ) < n := by exact_mod_cast hn
  unfold Close
  rw [le_div_iff₀ p, div_le_iff₀ p]
  constructor <;> linarith

theorem ranking (linked separate : Policy) (hard : ℕ → ℤ → Cycle)
    (m : ℕ) (hm : 32768 ≤ m) :
    let n := 2*m
    let x := receipt linked first n 0 0
    let y := receipt linked second n 0 0
    let a := solo separate first n 0 0
    let b := solo separate second n 0 0
    let h := rigid hard m 0
    x < a ∧ b < 0 ∧ 0 < y ∧ h < x ∧ h < y ∧
    0 < (x-a)+(y-b)/2 ∧ (x-a)+(y-b)/3 < 0 := by
  let n := 2*m
  have hn : 65536 ≤ n := by unfold n; omega
  have hp : 0 < n := by omega
  have r : (0:ℝ) < n := by exact_mod_cast hp
  have hc : Close (rigid hard m 0 / n) (323/1134) (1/400) := by
    have ⟨l,u⟩ := rigid_horizon hard m 0
    unfold Close
    rw [le_div_iff₀ r, div_le_iff₀ r]
    unfold n
    push_cast at l u ⊢
    constructor <;> linarith
  have t := contest _ _ _ _ _ _
    (finite_receipt linked first (fun _ _ => .inl rfl) n hn)
    (finite_receipt linked second (fun _ _ => .inr rfl) n hn)
    (solo_bound separate first _ (.inl ⟨rfl,rfl⟩) n hp)
    (solo_bound separate second _ (.inr ⟨rfl,rfl⟩) n hp) hc hc
  rw [← sub_div, ← sub_div, div_right_comm _ (n:ℝ) 2, div_right_comm _ (n:ℝ) 3,
      ← add_div, ← add_div] at t
  have neg : ∀ a : ℝ, a / n < 0 ↔ a < 0 := fun _ => by rw [div_lt_iff₀ r,zero_mul]
  simpa only [div_lt_div_iff_of_pos_right r, neg,
    div_pos_iff_of_pos_right r] using t

theorem inward (w : Row) (x y : ℤ) (h : x ≠ y) :
    (if y < x then L x y * w.a + 2*w.d else w.b + R x y * w.c) * 25
      ≤ 11 * mass w x y := by
  have ⟨ha,ha'⟩ := w.ha
  have ⟨hb,hb'⟩ := w.hb
  have ⟨hc,hc'⟩ := w.hc
  have ⟨hd,hd'⟩ := w.hd
  unfold mass raw L R
  split_ifs <;> first | omega | linarith

theorem score (a b x y z f : ℝ) :
    (z*(1-z)/f)*((x-a)+(y-b)) + (z*(1-z)-z*(1-z)/f)*(x-a) =
      z*(1-z)*((x-a)+(y-b)/f) := by
  simp only [div_eq_mul_inv]
  ring

end
end KitFlex
