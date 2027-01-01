import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! KIT_SPLIT.md. The six local score bounds come from kit_split.py.
The clock-producing allele's initial rise is treated in the note. -/
namespace KitSplit

-- Marginal sampling from site-local earnings. No division by the bit frequency.
theorem local_balance (q p base c₀ c₁ h₀ h₁ : ℝ) :
    let w := fun c h => (1-p)*base + p*((1-p)*c+p*h)
    q*w c₁ h₁ - q*((1-q)*w c₀ h₀ + q*w c₁ h₁) =
      q*(1-q)*p*((1-p)*(c₁-c₀)+p*(h₁-h₀)) := by
  dsimp
  ring

def nextBit (μ β x : ℝ) := μ+(1-2*μ)*(x+β*x*(1-x))

def Step (test : ℝ → Prop) (x y : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ 1 ∧ ∃ μ β : ℝ, 0 ≤ μ ∧ μ ≤ 1/100000000 ∧ test β ∧ y = nextBit μ β x

def Up := Step (fun β => 1/1800 ≤ β)
def Down := Step (fun β => β ≤ -1/2000)
def Slow := Step (fun β => β ≤ 1/400000)

theorem first_steps {x y : ℝ} (s : Step (fun β => β ≤ 1/47) x y) :
    y ≤ (48/47)*x + 1/100000000 := by
  obtain ⟨hx,ht,μ,β,hm,hu,hb,rfl⟩ := s
  have h : x+β*x*(1-x) ≤ (48/47)*x := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (mul_nonneg hx (sub_nonneg.mpr ht)),
      sq_nonneg x]
  unfold nextBit
  nlinarith only [hu, mul_nonneg hm hx, mul_le_mul_of_nonneg_left h
    (show 0 ≤ 1-2*μ by linarith)]

-- Apply to the largest of the five frequencies other than r(0,0).
theorem startup (q : ℕ → ℝ) (zero : q 0 = 0)
    (step : ∀ n, n < 250 → q n ≤ 1/10000 → q (n+1) ≤ (48/47)*q n + 1/100000000)
    (n : ℕ) (hn : n ≤ 250) : q n ≤ 1/10000 := by
  let cap : ℕ → ℝ := fun k => (47/100000000)*((48/47)^k-1)
  have bound : ∀ k ≤ 250, cap k ≤ 1/10000 := by
    intro k hk
    apply le_trans (b := cap 250)
    · unfold cap
      gcongr
      norm_num
    · unfold cap
      norm_num
  suffices q n ≤ cap n from this.trans (bound n hn)
  induction n with
  | zero => simp [zero, cap]
  | succ k ih =>
    have h := ih (by omega)
    apply (step k hn (h.trans (bound k (by omega)))).trans
    unfold cap at *
    rw [pow_succ]
    linarith

theorem repel {x y r : ℝ} (s : Down x y) (xr : x ≤ r)
    (hr : 1/10000 ≤ r) (hs : r ≤ 1/200) : y ≤ r := by
  obtain ⟨hx,ht,μ,β,hm,hu,hb,rfl⟩ := s
  have he : x+β*x*(1-x) ≤ r-r*(1-r)/2000 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (mul_nonneg hx (sub_nonneg.mpr ht)),
      mul_nonneg (sub_nonneg.mpr xr) (show 0 ≤ 1999+r+x by linarith)]
  have hf : r-r*(1-r)/2000 ≤ r - 1/100000000 := by
    nlinarith only [hr, mul_nonneg (show 0 ≤ r by linarith) (sub_nonneg.mpr hs)]
  unfold nextBit
  nlinarith only [hu, mul_nonneg hm (show 0 ≤ r-1/100000000 by linarith),
    mul_le_mul_of_nonneg_left (he.trans hf) (show 0 ≤ 1-2*μ by linarith)]

theorem small_drift {x y : ℝ} (s : Slow x y) (xs : x ≤ 1/200) :
    y ≤ x+3/100000000 := by
  obtain ⟨hx,ht,μ,β,hm,hu,hb,rfl⟩ := s
  have h : x+β*x*(1-x) ≤ x+2/100000000 := by
    nlinarith only [xs, mul_nonneg (sub_nonneg.mpr hb) (mul_nonneg hx (sub_nonneg.mpr ht)),
      sq_nonneg x]
  unfold nextBit
  nlinarith only [hu, mul_nonneg hm (show 0 ≤ x+2/100000000 by linarith),
    mul_le_mul_of_nonneg_left h (show 0 ≤ 1-2*μ by linarith)]

theorem grow {x y : ℝ} (s : Up x y) :
    999/1000 ≤ y ∨ x+x*(1-x)/2000 ≤ y := by
  obtain ⟨hx,ht,μ,β,hm,hu,hb,rfl⟩ := s
  have base : x + (1/1800)*x*(1-x) ≤ x+β*x*(1-x) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (mul_nonneg hx (sub_nonneg.mpr ht))]
  have floor : x + x*(1-x)/1800 - (3/100000000)*x ≤ nextBit μ β x := by
    have a := mul_nonneg (show 0 ≤ 1/100000000-μ by linarith)
      (show 0 ≤ x+(1/1800)*x*(1-x) by nlinarith [mul_nonneg hx (sub_nonneg.mpr ht)])
    unfold nextBit
    nlinarith only [hm,hx,a,sq_nonneg x,
      mul_le_mul_of_nonneg_left base (show 0 ≤ 1-2*μ by linarith)]
  rcases le_total x (999/1000) with l|r
  · right
    nlinarith only [floor, mul_nonneg hx (sub_nonneg.mpr l)]
  · left
    nlinarith only [floor, mul_nonneg (sub_nonneg.mpr r)
      (show 0 ≤ 1800 + 1/1000 - x - 1800*(3/100000000) by linarith)]

theorem stays {x y : ℝ} (s : Up x y) (h : 999/1000 ≤ x) : 999/1000 ≤ y := by
  rcases grow s with h'|h'
  · exact h'
  · nlinarith only [h,h',mul_nonneg s.1 (sub_nonneg.mpr s.2.1)]

-- Compare odds without division, including the boundary x=1.
theorem odds {x y r : ℝ} (s : Up x y) (hr : 0 ≤ r)
    (hx : 999/1000 ≤ x ∨ r*(1-x) ≤ x) :
    999/1000 ≤ y ∨ (1+1/2000)*r*(1-y) ≤ y := by
  rcases hx with h|h
  · exact Or.inl (stays s h)
  rcases grow s with h'|h'
  · exact Or.inl h'
  right
  have u : r*(1-y) ≤ x*(1-x/2000) := by
    nlinarith only [mul_le_mul_of_nonneg_left h' hr,
      mul_le_mul_of_nonneg_right h (show 0 ≤ 1-x/2000 by linarith [s.2.1])]
  nlinarith only [u, h', sq_nonneg x]

-- Use a linear lower bound over 2000 steps to avoid enormous powers.
def Reached (x r : ℝ) := 999/1000 ≤ x ∨ r*(1-x) ≤ x

theorem weaken {x r s : ℝ} (hr : Reached x r) (h : s ≤ r) : Reached x s := by
  rcases hr with h'|h'
  · exact Or.inl h'
  by_cases b : 999/1000 ≤ x
  · exact Or.inl b
  · exact Or.inr ((mul_le_mul_of_nonneg_right h (show 0 ≤ 1-x by linarith)).trans h')

theorem double (q : ℕ → ℝ) (t : ℕ) {r : ℝ} (hr : 0 ≤ r) (start : Reached (q t) r)
    (step : ∀ k : ℕ, k < 2000 → Up (q (t+k)) (q (t+k+1))) :
    Reached (q (t+2000)) (2*r) := by
  have b : ∀ k ≤ 2000, Reached (q (t+k)) ((1+(k:ℝ)/2000)*r) := by
    intro k hk
    induction k with
    | zero => simpa using start
    | succ k ih =>
      have g := odds (step k hk) (show 0 ≤ (1+(k:ℝ)/2000)*r by positivity)
        (ih (by omega))
      refine weaken g ?_
      push_cast
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hr]
  have h := b 2000 le_rfl
  norm_num at h
  exact h

theorem sweep (q : ℕ → ℝ) (t : ℕ) (seed : 1/1000000000 ≤ q t)
    (step : ∀ k : ℕ, k < 80000 → Up (q (t+k)) (q (t+k+1))) :
    999/1000 ≤ q (t+80000) := by
  have b : ∀ j ≤ 40, Reached (q (t+2000*j)) (2^j*(1/1000000000)) := by
    intro j hj
    induction j with
    | zero =>
      right
      simp only [pow_zero, one_mul, Nat.mul_zero, Nat.add_zero]
      linarith
    | succ j ih =>
      have g := double q (t+2000*j) (by positivity : (0:ℝ) ≤ 2^j*(1/1000000000))
        (ih (by omega)) (fun k hk => by
          rw [Nat.add_assoc]
          exact step (2000*j+k) (by omega))
      rw [show t+2000*(j+1) = t+2000*j+2000 by omega,
        show (2:ℝ)^(j+1)*(1/1000000000) = 2*(2^j*(1/1000000000)) by rw [pow_succ]; ring]
      exact g
  have u : Reached (q (t+80000)) 999 := weaken (b 40 le_rfl) (by norm_num)
  rcases u with h|h
  · exact h
  · linarith

-- Reindex the process at the end of its 250-step start.
structure Bits where
  y : ℝ
  z : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Room (x : Bits) (w : ℝ) : Prop :=
  x.z ≤ 1/10000 ∧ x.c ≤ 1/10000 ∧ x.b ≤ w ∧ x.d ≤ w

def Ready (x : Bits) : Prop :=
  Room x (1/200) ∧ 999/1000 ≤ x.a ∧ 999/1000 ≤ x.y

structure Cheap (x y : Bits) : Prop where
  z : Down x.z y.z
  c : Down x.c y.c
  b : Slow x.b y.b
  d : Slow x.d y.d
  a : Up x.a y.a
  signal : 999/1000 ≤ x.a → Up x.y y.y
  late : Ready x → Down x.b y.b ∧ Down x.d y.d

def Cold (x : Bits) := x.y ≤ 1/10000 ∧ x.z ≤ 1/10000 ∧ x.c ≤ 1/10000

theorem quiet (q : ℕ → Bits) (h : Cold (q 0))
    (step : ∀ n, Cold (q n) → Down (q n).y (q (n+1)).y ∧
      Down (q n).z (q (n+1)).z ∧ Down (q n).c (q (n+1)).c) (n : ℕ) : Cold (q n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨y,z,c⟩ := step n ih
    exact ⟨repel y ih.1 le_rfl (by norm_num), repel z ih.2.1 le_rfl (by norm_num),
      repel c ih.2.2 le_rfl (by norm_num)⟩

theorem slow_window (q : ℕ → Bits) (h : Room (q 0) (1/10000))
    (step : ∀ n, Room (q n) (1/200) → Cheap (q n) (q (n+1)))
    (n : ℕ) (hn : n ≤ 160000) : Room (q n) (1/200) := by
  let ramp (j : ℕ) := (1/10000:ℝ)+j*(3/100000000)
  have cap : ∀ j ≤ 160000, ramp j ≤ 1/200 := by
    intro j hj
    have bound : (j:ℝ) ≤ 160000 := by exact_mod_cast hj
    unfold ramp
    linarith
  have atN : Room (q n) (ramp n) := by
    induction n with
    | zero => simpa [ramp] using h
    | succ k ih =>
      obtain ⟨z,c,b,d⟩ := ih (by omega)
      have g := cap k (by omega)
      have o := step k ⟨z,c,b.trans g,d.trans g⟩
      have r : ramp (k+1) = ramp k + 3/100000000 := by unfold ramp; push_cast; ring
      rw [r]
      exact ⟨repel o.z z le_rfl (by norm_num), repel o.c c le_rfl (by norm_num),
        (small_drift o.b (b.trans g)).trans (add_le_add b le_rfl),
        (small_drift o.d (d.trans g)).trans (add_le_add d le_rfl)⟩
  exact ⟨atN.1,atN.2.1,atN.2.2.1.trans (cap _ hn),atN.2.2.2.trans (cap _ hn)⟩

theorem keep {x y : Bits} (s : Cheap x y) (r : Ready x) : Ready y := by
  obtain ⟨b,d⟩ := s.late r
  obtain ⟨⟨hz,hc,hb,hd⟩,ha,hy⟩ := r
  exact ⟨⟨repel s.z hz le_rfl (by norm_num), repel s.c hc le_rfl (by norm_num),
    repel b hb (by norm_num) le_rfl, repel d hd (by norm_num) le_rfl⟩,
    stays s.a ha, stays (s.signal ha) hy⟩

theorem split_selection (q : ℕ → Bits) (h : Room (q 0) (1/10000))
    (seed : ∀ n, 1/1000000000 ≤ (q n).a ∧ 1/1000000000 ≤ (q n).y)
    (step : ∀ n, Room (q n) (1/200) → Cheap (q n) (q (n+1)))
    (n : ℕ) (hn : 160000 ≤ n) : Ready (q n) := by
  have law : ∀ k ≤ 160000, Cheap (q k) (q (k+1)) :=
    fun k hk => step k (slow_window q h step k hk)
  have a₀ : 999/1000 ≤ (q 80000).a := by
    have u := sweep (fun k => (q k).a) 0 (seed 0).1
      (fun k hk => (law (0+k) (by omega)).a)
    exact u
  have a : ∀ k, 80000 ≤ k → k ≤ 160000 → 999/1000 ≤ (q k).a := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => a₀
    | succ j hj ih =>
      intro upper
      exact stays (law j (by omega)).a (ih (by omega))
  have y : 999/1000 ≤ (q 160000).y :=
    sweep (fun k => (q k).y) 80000 (seed 80000).2
      (fun k hk => (law (80000+k) (by omega)).signal (a _ (by omega) (by omega)))
  induction n, hn using Nat.le_induction with
  | base => exact ⟨slow_window q h step 160000 le_rfl, a 160000 (by omega) le_rfl, y⟩
  | succ j hj ih => exact keep (step j ih.1) ih

-- The work count and the pooled receipt measure are separate comparisons.
theorem more_work {p x fa aa : ℝ} (hp : 999/1000 ≤ p) (ht : p ≤ 1)
    (hx : 49/50 ≤ x) (hu : x ≤ 1) (hf : 0 ≤ fa) (ha : 1741 ≤ aa) :
    2079 < p*(1-p)*fa+p^2*(x*2091+(1-x)*aa) := by
  have v := mul_nonneg (mul_nonneg (show 0 ≤ p by linarith) (sub_nonneg.mpr ht)) hf
  have w : 2084 ≤ x*2091+(1-x)*aa := by
    nlinarith only [hx,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ha)]
  have pp : (999/1000:ℝ)^2 ≤ p^2 := by nlinarith
  nlinarith only [v,pp,mul_nonneg (sq_nonneg p) (sub_nonneg.mpr w)]

theorem lost_income {p x fa aa : ℝ} (hp : 999/1000 ≤ p) (ht : p ≤ 1)
    (hx : 49/50 ≤ x) (hu : x ≤ 1) (hf : -14000 ≤ fa) (ha : aa ≤ 72428) :
    93 < p*(1-p)*fa + p^2*(71924-(x*71804+(1-x)*aa)) := by
  have v : -14 ≤ p*(1-p)*fa := by
    have u : 0 ≤ p*(1-p) := mul_nonneg (by linarith) (sub_nonneg.mpr ht)
    nlinarith only [mul_le_mul_of_nonneg_left hf u, hp, sq_nonneg (1-p)]
  have w : 10752/100 ≤ 71924-(x*71804+(1-x)*aa) := by
    nlinarith only [hx,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ha)]
  have pp : (999/1000:ℝ)^2 ≤ p^2 := by nlinarith
  nlinarith only [v,pp,mul_nonneg (sq_nonneg p) (sub_nonneg.mpr w)]

-- Marginals are reassembled by independent draws at birth.
def shortage (x : Bits) := x.y*(1-x.z)*x.a*(1-x.b)*(1-x.c)*(1-x.d)
def abundance (x : Bits) := (1-x.y)*x.z*(1-x.a)*x.b*(1-x.c)*(1-x.d)

theorem shortage_share {x : Bits} (r : Ready x) : 49/50 < shortage x := by
  obtain ⟨⟨hz,hc,hb,hd⟩,ha,hy⟩ := r
  have b : 0 ≤ x.y := by linarith
  have c : 0 ≤ x.a := by linarith
  have k : 0 ≤ 1-x.z := by linarith
  have j : 0 ≤ 1-x.c := by linarith
  have l : 0 ≤ 1-x.b := by linarith
  unfold shortage
  calc
    _ < (999:ℝ)/1000*(1-1/10000)*(999/1000)*(1-1/200)*(1-1/10000)*(1-1/200) := by norm_num
    _ ≤ _ := by gcongr

theorem silent_share {x : Bits} (r : Cold x) : 9998/10000 < (1-x.y)*(1-x.z) := by
  obtain ⟨hy,hz,_⟩ := r
  have h : 0 ≤ 1-x.y := by linarith
  calc
    _ < (1-(1:ℝ)/10000)*(1-1/10000) := by norm_num
    _ ≤ _ := by gcongr

-- Initially only the rule for an absent pulse differs. The following
-- alternative region becomes invariant once z (send on high) reaches 5%.
def Other (x : Bits) := x.y ≤ 1/2000 ∧ 1/20 ≤ x.z ∧ x.a ≤ 1/200 ∧
    1-x.b ≤ 1/2000 ∧ x.c ≤ 1/2000 ∧ x.d ≤ 1/2000

theorem stable_cap {x y r γ : ℝ} (s : Step (fun β => β ≤ -γ) x y)
    (h : x ≤ r) (hg : 0 ≤ γ) (ht : γ ≤ 1)
    (price : 1/100000000 ≤ γ*r*(1-r)) : y ≤ r := by
  obtain ⟨hx,hx',μ,β,hm,hu,hb,rfl⟩ := s
  have g : 0 ≤ 1-γ+γ*r+γ*x := by
    nlinarith only [ht, mul_nonneg hg (hx.trans h), mul_nonneg hg hx]
  have f : x+β*x*(1-x) ≤ r-γ*r*(1-r) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (mul_nonneg hx (sub_nonneg.mpr hx')),
      mul_nonneg (sub_nonneg.mpr h) g]
  have u : 0 ≤ r-γ*r*(1-r) := by
    nlinarith only [mul_nonneg (hx.trans h) (sub_nonneg.mpr ht),
      mul_nonneg hg (sq_nonneg r)]
  unfold nextBit
  nlinarith only [hu, price, mul_nonneg hm u, mul_le_mul_of_nonneg_left f
    (show 0 ≤ 1-2*μ by linarith)]

def Fade := Step (fun β => β ≤ -(1/2500))

theorem fade {x y : ℝ} (s : Fade x y) (h : x ≤ 1/2000) : y ≤ 1/2000 :=
  stable_cap (γ := 1/2500) s h (by norm_num) (by norm_num) (by norm_num)

structure Alternate (x y : Bits) : Prop where
  yOff : Fade x.y y.y
  zOn : Up x.z y.z
  aOff : Step (fun β => β ≤ -(1/10000)) x.a y.a
  bOn : Fade (1-x.b) (1-y.b)
  cOff : Fade x.c y.c
  dOff : Fade x.d y.d

theorem keep_other {x y : Bits} (r : Other x) (s : Alternate x y) : Other y := by
  obtain ⟨hy,hz,ha,hb,hc,hd⟩ := r
  have u : 1/20 ≤ y.z := by
    rcases grow s.zOn with l|l
    · linarith
    · nlinarith only [l,hz,mul_nonneg s.zOn.1 (sub_nonneg.mpr s.zOn.2.1)]
  exact ⟨fade s.yOff hy,u,stable_cap (γ := 1/10000) s.aOff ha
    (by norm_num) (by norm_num) (by norm_num),
    fade s.bOn hb,fade s.cOff hc,fade s.dOff hd⟩

theorem other_share {x : Bits} (r : Other x) (h : 999/1000 ≤ x.z) :
    99/100 < abundance x := by
  obtain ⟨hy,_,ha,hb,hc,hd⟩ := r
  have u : 1-1/2000 ≤ x.b := by linarith
  have v : 0 ≤ x.b := by linarith
  have w : 0 ≤ x.z := by linarith
  have h₁ : 0 ≤ 1-x.y := by linarith
  have h₂ : 0 ≤ 1-x.a := by linarith
  have h₃ : 0 ≤ 1-x.c := by linarith
  unfold abundance
  calc
    _ < (1-(1:ℝ)/2000)*(999/1000)*(1-1/200)*(1-1/2000)*(1-1/2000)*(1-1/2000) := by norm_num
    _ ≤ _ := by gcongr

theorem alternate_selection (q : ℕ → Bits) (h : Other (q 0))
    (step : ∀ n, Other (q n) → Alternate (q n) (q (n+1)))
    (n : ℕ) (hn : 80000 ≤ n) : 99/100 < abundance (q n) := by
  have inv : ∀ k, Other (q k) := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih => exact keep_other ih (step k ih)
  have g : 999/1000 ≤ (q 80000).z :=
    sweep (fun j => (q j).z) 0 (by linarith [h.2.1])
      (fun k _ => (step (0+k) (inv _)).zOn)
  apply other_share (inv n)
  induction n, hn using Nat.le_induction with
  | base => exact g
  | succ j hj ih => exact stays (step j (inv j)).zOn ih

theorem complement (μ β x : ℝ) : 1-nextBit μ β x = nextBit μ (-β) (1-x) := by
  unfold nextBit
  ring

-- The lower and upper bound allow different A frequencies in the two populations.
def income (p base fa aa : ℝ) := (1-p)*base+p*(1-p)*fa+p^2*aa

theorem lower_income {p base fa aa good low x : ℝ}
    (hp : 999/1000 ≤ p) (ht : p ≤ 1)
    (hb : 0 ≤ base) (hf : 0 ≤ fa) (hn : 0 ≤ low) (hl : low ≤ aa)
    (hg : low ≤ good) (hx : 99/100 ≤ x) (hu : x ≤ 1) :
    (999/1000)^2*(99/100*good+1/100*low) ≤ income p base fa (x*good+(1-x)*aa) := by
  have c : 99/100*good+1/100*low ≤ x*good+(1-x)*aa := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl),
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hg)]
  have u : 0 ≤ p := by linarith
  have v := sub_nonneg.mpr ht
  have g := hn.trans hg
  unfold income
  apply le_trans (mul_le_mul (show (999/1000:ℝ)^2 ≤ p^2 by nlinarith) c
    (by positivity) (sq_nonneg p))
  exact le_add_of_nonneg_left (add_nonneg (mul_nonneg v hb) (mul_nonneg (mul_nonneg u v) hf))

theorem upper_income {p base fa aa bad top x : ℝ}
    (hp : 999/1000 ≤ p) (ht : p ≤ 1) (hb : 0 ≤ base) (hf : 0 ≤ fa)
    (hn : 0 ≤ bad) (hl : aa ≤ top) (hg : bad ≤ top) (hx : 49/50 ≤ x) (hu : x ≤ 1) :
    income p base fa (x*bad+(1-x)*aa) ≤
      (base+fa)/1000+(49/50*bad+1/50*top) := by
  have c : x*bad+(1-x)*aa ≤ 49/50*bad+1/50*top := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl),
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hg)]
  have u : p*(1-p) ≤ 1/1000 := by nlinarith [sq_nonneg (1-p)]
  have g := hn.trans hg
  have v : p^2*(x*bad+(1-x)*aa) ≤ 1*(49/50*bad+1/50*top) :=
    (mul_le_mul_of_nonneg_left c (sq_nonneg p)).trans
      (mul_le_mul_of_nonneg_right (show p^2 ≤ 1 by nlinarith) (by positivity))
  unfold income
  nlinarith only [v, mul_le_mul_of_nonneg_right u hf,
    mul_le_mul_of_nonneg_right (show 1-p ≤ 1/1000 by linarith) hb]

theorem both_gain :
    (170:ℝ) < (999/1000)^2*(99/100*43732+1/100*36000) -
       ((3344+60000)/1000+(49/50*43324+1/50*43732)) ∧
    (55:ℝ) < (999/1000)^2*(99/100*28696+1/100*22900) -
       ((576+40000)/1000+(49/50*28480+1/50*28696)) := by
  norm_num

end KitSplit
