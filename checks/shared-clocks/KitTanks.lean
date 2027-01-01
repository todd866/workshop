import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! KIT_TANKS.md. Accepted events only. A state includes balances, remaining
    local fuel and receipts. The finite contact data are checked separately. -/
namespace KitTanks
variable {S : Type*} {r : S → S → Prop}

def Diamond (r : S → S → Prop) : Prop :=
  ∀ {x y z}, r x y → r x z → y = z ∨ ∃ w, r y w ∧ r z w

inductive Ends (r : S → S → Prop) : S → S → Prop
  | halt {x} : (∀ y, ¬ r x y) → Ends r x x
  | go {x y z} : r x y → Ends r y z → Ends r x z

theorem existsEnd (fuel : S → ℕ) (burn : ∀ {x y}, r x y → fuel y < fuel x)
    (x : S) : ∃ z, Ends r x z := by
  suffices h : ∀ n, ∀ a, fuel a ≤ n → ∃ z, Ends r a z from h _ x le_rfl
  intro n
  induction n with
  | zero =>
    intro a ha
    exact ⟨a, .halt fun b h => (Nat.not_lt_zero _) ((burn h).trans_le ha)⟩
  | succ n ih =>
    intro a ha
    by_cases h : ∃ b, r a b
    · obtain ⟨b,hab⟩ := h
      obtain ⟨z,hz⟩ := ih b (Nat.le_of_lt_succ ((burn hab).trans_le ha))
      exact ⟨z,.go hab hz⟩
    · exact ⟨a,.halt fun b t => h ⟨b,t⟩⟩

theorem keepEnd (hd : Diamond r) {x z : S} (hx : Ends r x z) :
    ∀ y, r x y → Ends r y z := by
  induction hx with
  | halt h => exact fun y t => (h y t).elim
  | go ha next ih =>
    intro y hy
    rcases hd ha hy with e | ⟨w,hw,hy'⟩
    · exact e ▸ next
    · exact .go hy' (ih w hw)

theorem uniqueEnd (hd : Diamond r) {x y z : S}
    (p : Ends r x y) (q : Ends r x z) : y = z := by
  induction p with
  | halt h =>
    cases q with
    | halt => rfl
    | go a _ => exact (h _ a).elim
  | go h _ ih => exact ih (keepEnd hd q _ h)

-- A completed path can be replayed with surplus packets. Any continuation
-- can only add receipts. The state map may add different local fuel amounts.
theorem monotoneEnd (hd : Diamond r) (plus : S → S)
    (lift : ∀ {x y}, r x y → r (plus x) (plus y))
    (pay : S → ℕ) (free : ∀ x, pay (plus x) = pay x)
    (earn : ∀ {x y}, r x y → pay x ≤ pay y)
    {x y z : S} (p : Ends r x y) (q : Ends r (plus x) z) :
    pay y ≤ pay z := by
  have grows : ∀ {a b}, Ends r a b → pay a ≤ pay b := by
    intro a b h
    induction h with
    | halt => exact le_rfl
    | go step _ ih => exact (earn step).trans ih
  induction p with
  | halt => simpa only [free] using grows q
  | go h _ ih => exact ih (keepEnd hd q _ (lift h))

-- Exactly one side can afford a high at a funded tie.
theorem permission (l r k q : ℕ) (hq : k < q)
    (bal : l+r+1 = q) : (k ≤ l ↔ ¬ q-k ≤ r) ∧ (l < k ↔ q-k ≤ r) := by
  omega

-- A full repeat is a finite sequence of steps. Peel it off any execution,
-- regardless of which admissible sites the execution actually used.
theorem strip {x y z : S} (hd : Diamond r)
    (p : Relation.ReflTransGen r x y) (q : Ends r x z) : Ends r y z := by
  induction p with
  | refl => exact q
  | tail _ h ih => exact keepEnd hd ih _ h

theorem stride (f : ℕ → ℤ) (a : ℤ) (n d : ℕ)
    (step : ∀ t, n ≤ t → f (t+d) = f t + a) (k : ℕ) :
    f (n+k*d) = f n + (k:ℤ)*a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, step _ (by omega), ih]
    push_cast
    ring

-- Receipts (a,b), (c,d), (a,b), (g,h) in order FF, FA, AF, AA.
def total (a b c d g h p : ℝ) : ℝ :=
  (a+b)*(1-p) + (c+d)*p*(1-p) + (g+h)*p^2

def represented (a d g h p : ℝ) : ℝ := (a+d)*p*(1-p)+(g+h)*p^2

theorem price (a b c d g h p : ℝ) :
    represented a d g h p - p*total a b c d g h p =
      p*(1-p)*((d-b)*(1-p)+(g+h-c-b)*p) := by
  unfold total represented
  ring

theorem within (a b c d g h p : ℝ) :
    represented a d g h p - p*total a b c d g h p =
      p*(1-p)*(d-c+a-b)/2 +
      (p*(1-p)*(c+d+a+b)/2 + (g+h)*p^2 - p*total a b c d g h p) := by
  unfold represented
  ring

-- Every 60 extra packets per site (past endpoint saturation) change the
-- two successful rows by equal amounts, even when their startup pay differs.
theorem gains (a b c d g h k : ℤ) :
    let C := c+6300*k
    let D := d+5040*k
    let G := g+6300*k
    let H := h+5040*k
    (D-b = d-b+5040*k) ∧ (G+H-C-b = g+h-c-b+5040*k) ∧
      (D-C+a-b = d-c+a-b-1260*k) ∧ (C-G = c-g) ∧ (C+D-G-H = c+d-g-h) := by
  dsimp
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

-- At an interior equilibrium z the new error is an exact positive
-- multiple of the old error. In particular, there is no overshoot.
theorem error (a b c d g h p z : ℝ)
    (eq : (c+d-g-h)*z = d-b) :
    represented a d g h p - z*total a b c d g h p =
      (p-z)*((a+b)*(1-p)+(g+h)*p) := by
  unfold represented total
  linear_combination (p^2 - p) * eq

theorem factor (a b c d g h p : ℝ) (hp : 0 < p) (hi : p < 1)
    (pos : 0 < a+b) (q : 0 < g+h) (diff : 0 < c+d-g-h) :
    0 < (a+b)*(1-p)+(g+h)*p ∧
    (a+b)*(1-p)+(g+h)*p < total a b c d g h p := by
  have h₁ := mul_pos pos (sub_pos.mpr hi)
  have h₂ := mul_pos q hp
  refine ⟨add_pos h₁ h₂, ?_⟩
  unfold total
  linarith only [mul_pos (mul_pos hp (sub_pos.mpr hi)) diff]

theorem coexistence_110 :
    (6156:ℝ) - 6635*(6156/6635) = 0 ∧ 0 < (6156:ℝ)/6635 ∧
    (6156:ℝ)/6635 < 1 := by norm_num

-- The contraction factor is uniformly below one on the interval
-- bounded by the initial frequency and the interior equilibrium.
theorem trap {x z y l m G V W : ℝ}
    (left : l ≤ x) (right : x ≤ 1-l) (hl : 0 < l)
    (zl : l ≤ z) (zr : z ≤ 1-l)
    (hg : 0 < G) (hw : 0 < W) (wm : W ≤ m)
    (den : V = W+G*x*(1-x)) (rec : (y-z)*V = (x-z)*W) :
    (l ≤ y ∧ y ≤ 1-l) ∧ |y-z| ≤ m/(m+G*l^2)*|x-z| := by
  have wl := mul_le_mul left (show l ≤ 1-x by linarith) hl.le (by linarith)
  have δ : G*l^2 ≤ G*x*(1-x) := by
    nlinarith only [mul_le_mul_of_nonneg_left wl hg.le]
  have gap : 0 < G*l^2 := by positivity
  have hm := hw.trans_le wm
  have v : W < V := by linarith
  have hv := hw.trans v
  have eq : y-z = W/V*(x-z) := by
    rw [div_mul_eq_mul_div, eq_div_iff hv.ne', rec, mul_comm]
  have ha : 0 < W/V := by positivity
  have hb : W/V < 1 := (div_lt_one hv).mpr v
  have upper : W/V ≤ m/(m+G*l^2) := by
    apply (div_le_div_iff₀ hv (by positivity : 0 < m+G*l^2)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right wm gap.le,
      mul_le_mul_of_nonneg_left (show W+G*l^2 ≤ V by linarith) hm.le]
  refine ⟨⟨?_,?_⟩, ?_⟩
  · nlinarith only [eq, mul_nonneg ha.le (sub_nonneg.mpr left),
      mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr zl)]
  · nlinarith only [eq, mul_nonneg ha.le (sub_nonneg.mpr right),
      mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr zr)]
  · rw [eq, abs_mul, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_right upper (abs_nonneg _)

theorem converges (x : ℕ → ℝ) {z l m G : ℝ}
    (hl : 0 < l) (hm : 0 < m) (hg : 0 < G)
    (zl : l ≤ z) (zr : z ≤ 1-l)
    (init : l ≤ x 0 ∧ x 0 ≤ 1-l)
    (step : ∀ n, l ≤ x n → x n ≤ 1-l → ∃ W : ℝ, 0 < W ∧ W ≤ m ∧
      (x (n+1)-z)*(W+G*x n*(1-x n)) = (x n-z)*W) :
    Filter.Tendsto (fun n => |x n-z|) Filter.atTop (nhds 0) := by
  let c := m/(m+G*l^2)
  have hc : 0 < c := by unfold c; positivity
  have h1 : c < 1 := (div_lt_one (by positivity : 0 < m+G*l^2)).mpr
    (lt_add_of_pos_right _ (by positivity))
  have aux : ∀ n : ℕ, (l ≤ x n ∧ x n ≤ 1-l) ∧ |x n-z| ≤ c^n*|x 0-z| := by
    intro n
    induction n with
    | zero => exact ⟨init, by simp⟩
    | succ n ih =>
      obtain ⟨w,hw,wm,eq⟩ := step n ih.1.1 ih.1.2
      obtain ⟨stay,small⟩ := trap ih.1.1 ih.1.2 hl zl zr hg hw wm rfl eq
      rw [pow_succ', mul_assoc]
      exact ⟨stay, small.trans (mul_le_mul_of_nonneg_left ih.2 hc.le)⟩
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one hc.le h1).mul_const |x 0-z|
  rw [zero_mul] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun n => abs_nonneg _) (fun n => (aux n).2)

-- Each row is an equiprobable assignment of four local fuel tanks.
def row (a b c d : ℕ) (i : Fin 4) : ℕ :=
  if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d

def evenLaw := [row 130 110 110 110, row 110 130 110 120,
               row 110 130 120 110, row 130 110 120 120]
def oddLaw := [row 110 130 110 110, row 130 110 110 120,
              row 130 110 120 110, row 110 130 120 120]

theorem samePairs : ∀ i j : Fin 4,
    (evenLaw.map fun r => (r i,r j)).Perm (oddLaw.map fun r => (r i,r j)) := by
  decide

theorem sameTotals :
    (evenLaw.map fun r => r 0+r 1+r 2+r 3) =
    (oddLaw.map fun r => r 0+r 1+r 2+r 3) := by decide

theorem differentTriple :
    (110,110,110) ∈ evenLaw.map (fun r => (r 1,r 2,r 3)) ∧
    (110,110,110) ∉ oddLaw.map (fun r => (r 1,r 2,r 3)) := by decide

-- The four role totals below are data from the rotor replay. t denotes
-- the mixture weight of the odd law. p denotes A frequency.
theorem paritySelection (t p : ℝ) :
    represented 3344 (26580+120*t) (27916+132*t) (16144+120*t) p -
      p*total 3344 576 (43528+144*t) (26580+120*t) (27916+132*t) (16144+120*t) p =
    p*(1-p)*((26004+120*t)*(1-p)+(108*t-44)*p) := by
  rw [price]
  ring

theorem transition (t : ℝ) : (108*t-44 < 0 ↔ t < 11/27) ∧
    (108*t-44 = 0 ↔ t = 11/27) := by
  constructor <;> constructor <;> intro h <;> linarith

theorem equilibrium :
    (26004:ℝ) - 26048*(591/592) = 0 ∧ (0:ℝ) < 591/592 ∧ (591:ℝ)/592 < 1 :=
  by norm_num


-- One unit of seller surplus gives one ticket bearing the seller rule
-- and group routing bit. Free recombination draws from the two marginals.
def pool (p t : ℝ) :=
  total 3344 576 (43528+144*t) (26580+120*t) (27916+132*t) (16144+120*t) p

def permit (p t : ℝ) :=
  represented 3344 (26580+120*t) (27916+132*t) (16144+120*t) p

theorem margin (p : ℝ) : pool p 1 - pool p 0 = p*(264-12*p) := by
  unfold pool total
  ring

theorem reweight (p t : ℝ) :
    t*pool p 1 - t*pool p t = t*(1-t)*p*(264-12*p) := by
  unfold pool total
  ring

theorem budget {p t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    3920 ≤ pool p t ∧ pool p t ≤ 70372 := by
  have a := sub_nonneg.mpr hp'
  have b := mul_nonneg hp a
  have c := sq_nonneg p
  unfold pool total
  constructor
  · nlinarith only [b,c,mul_nonneg ht b,mul_nonneg ht c]
  · nlinarith only [a,c,mul_nonneg (sub_nonneg.mpr ht') b,
      mul_nonneg (sub_nonneg.mpr ht') c]

theorem squeezeStep {m x y D : ℝ} (hm : 0 < m) (hx : x ≤ 1)
    (lo : 3920 ≤ D) (hi : D ≤ 70372)
    (gain : 10*m*(1-x) ≤ y-x*D) (cap : y ≤ D) :
    (x ≤ y/D ∧ y/D ≤ 1) ∧ 1-y/D ≤ (1-10*m/70372)*(1-x) := by
  have hD : 0 < D := by linarith
  have a : 0 ≤ 10*m*(1-x) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr hx)
  refine ⟨⟨(le_div_iff₀ hD).mpr (by linarith), (div_le_one hD).mpr cap⟩, ?_⟩
  rw [sub_le_comm, le_div_iff₀ hD]
  nlinarith only [gain,mul_nonneg a (sub_nonneg.mpr hi)]

theorem jointStep {m p t : ℝ} (hm : 0 < m) (mp : m ≤ p)
    (hi : p ≤ 1) (ht : 1/2 ≤ t) (ht' : t ≤ 1) :
    let D := pool p t
    let u := permit p t/D
    let v := t*pool p 1/D
    ((p ≤ u ∧ u ≤ 1) ∧ 1-u ≤ (1-10*m/70372)*(1-p)) ∧
    ((t ≤ v ∧ v ≤ 1) ∧ 1-v ≤ (1-10*m/70372)*(1-t)) := by
  have hp := hm.le.trans mp
  have tl : 0 ≤ t := by linarith
  have a := sub_nonneg.mpr hi
  have b := sub_nonneg.mpr ht'
  obtain ⟨lo,up⟩ := budget hp hi tl ht'
  constructor
  · apply squeezeStep hm hi lo up
    · unfold permit pool
      rw [paritySelection]
      have z : 10 ≤ (26004+120*t)*(1-p)+(108*t-44)*p := by
        nlinarith only [mul_nonneg (show 0 ≤ 26004+120*t-10 by linarith) a,
          mul_nonneg (show 0 ≤ 108*t-44-10 by linarith) hp]
      nlinarith only [mul_nonneg (sub_nonneg.mpr z) (mul_nonneg hp a),
        mul_nonneg (sub_nonneg.mpr mp) a]
    · apply sub_nonneg.mp
      rw [show pool p t - permit p t = (1-p)*(3920+(40184+144*t)*p) by
        unfold pool total permit represented; ring]
      exact mul_nonneg a (by positivity)
  · apply squeezeStep hm ht' lo up
    · rw [reweight]
      have z : 10 ≤ t*(264-12*p) := by
        nlinarith only [ht,mul_nonneg tl a]
      nlinarith only [mul_nonneg (sub_nonneg.mpr z) (mul_nonneg hp b),
        mul_nonneg (sub_nonneg.mpr mp) b]
    · apply sub_nonneg.mp
      rw [show pool p t - t*pool p 1 = (1-t)*pool p 0 by unfold pool total; ring]
      exact mul_nonneg b (by linarith [(budget hp hi le_rfl zero_le_one).1])

-- No lower bound on initial A frequency except positivity. At t₀=1/2
-- all three routing bits start mutually independent.
theorem selectionLimit (p t : ℕ → ℝ)
    (hp : 0 < p 0) (hi : p 0 ≤ 1) (ht : t 0 = 1/2)
    (sp : ∀ n, p (n+1) = permit (p n) (t n) / pool (p n) (t n))
    (st : ∀ n, t (n+1) = t n*pool (p n) 1 / pool (p n) (t n)) :
    Filter.Tendsto p Filter.atTop (nhds 1) ∧
    Filter.Tendsto t Filter.atTop (nhds 1) := by
  let c := 1-10*p 0/70372
  have hc : 0 ≤ c := by unfold c; linarith
  have hc' : c < 1 := by unfold c; linarith
  have aux : ∀ n : ℕ, ((p 0 ≤ p n ∧ p n ≤ 1) ∧ (1/2 ≤ t n ∧ t n ≤ 1)) ∧
      (1-p n ≤ c^n ∧ 1-t n ≤ c^n) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero,ht]
      exact ⟨⟨⟨le_rfl,hi⟩,⟨le_rfl,by norm_num⟩⟩,by constructor <;> linarith⟩
    | succ n ih =>
      obtain ⟨⟨⟨mp,p1⟩,⟨tl,t1⟩⟩,px,tx⟩ := ih
      obtain ⟨⟨⟨f,g⟩,j⟩,⟨u,v⟩,k⟩ := jointStep hp mp p1 tl t1
      rw [sp,st,pow_succ']
      exact ⟨⟨⟨mp.trans f,g⟩,⟨tl.trans u,v⟩⟩,j.trans (mul_le_mul_of_nonneg_left px hc),
        k.trans (mul_le_mul_of_nonneg_left tx hc)⟩
  have lim : Filter.Tendsto (fun n : ℕ => 1-c^n) Filter.atTop (nhds (1:ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc hc')
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le lim tendsto_const_nhds
      (fun n => by linarith [(aux n).2.1]) (fun n => (aux n).1.1.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le lim tendsto_const_nhds
      (fun n => by linarith [(aux n).2.2]) (fun n => (aux n).1.2.2)⟩

end KitTanks
