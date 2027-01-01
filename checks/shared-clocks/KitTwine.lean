import KitLoom

/-! Local rotations, order totals and a conditional selection bound. See KIT_TWINE.md. -/
namespace KitTwine
open KitLoom

section Fibre
variable {G : Type*} [AddCommGroup G]

/-- With signed coordinates each local change transfers a free angle.
Prescribe the first three ports. The sum fixes the fourth. -/
theorem fill (a b c d x y z : G) :
    ∃! p : G × G × G, a+p.1 = x ∧ b-p.1+p.2.1 = y ∧ c-p.2.1+p.2.2 = z ∧
       d-p.2.2 = a+b+c+d-x-y-z := by
  refine ⟨(x-a,y-b+(x-a),z-c+(y-b+(x-a))), ?_, ?_⟩
  · dsimp
    refine ⟨?_, ?_, ?_, ?_⟩ <;> abel
  · rintro ⟨i,j,k⟩ ⟨hi,hj,hk,_⟩
    dsimp at *
    subst x y z
    ext <;> dsimp <;> abel

theorem invariant (a b c d i j k : G) :
    (a+i)+(b-i+j)+(c-j+k)+(d-k) = a+b+c+d := by abel
end Fibre

/-- 0 is always a positive port. Pair it with j and record both ranks. -/
def pairTotals (w : List ℕ) (j : ℕ) : List ℕ :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)].map fun (x,y) =>
    ((layouts.zip w).map fun (l,n) =>
      if (l[x]? == some 0 && l[y]? == some j) || (l[x]? == some j && l[y]? == some 0)
      then n else 0).sum

def rankTotals (w : List ℕ) (j : ℕ) :=
  (List.range 4).map fun x =>
    ((layouts.zip w).map fun (l,n) => if l[x]? == some j then n else 0).sum

set_option maxHeartbeats 3000000 in
theorem totals :
    (counts.sum = 6184) ∧
    ([1,2,3].map (pairTotals counts) =
      [[1028,1032,1032,1032,1032,1028],[1040,1028,1024,1024,1028,1040],
       [1000,1020,1032,1040,1044,1048]]) ∧
    ((List.range 4).map (rankTotals counts) =
      [[1526,1542,1554,1562],[1566,1550,1538,1530],
       [1566,1550,1538,1530],[1526,1542,1554,1562]]) := by
  rw [experiments]
  decide +kernel

noncomputable section
/-- Rank of a singleton sign among four ports. -/
theorem singleton (a b c d : ℝ) (mass : a+b+c+d = 1) (first : b+2*c+3*d = 3/2)
    (second : c+3*d = 1) :
    4*(1526*a+1542*b+1554*c+1562*d) = 6184 ∧
    4*(1566*a+1550*b+1538*c+1530*d) = 6184 := by
  constructor <;> linarith

def inside (h : ℝ) := 2*((1-h)^3+h^3)
def alt (h : ℝ) := 12*h^2*(1-h)
def splitDensity (h : ℝ) := 6*(1-h)^2-5*(1-h)^3+h^3
def outer (h : ℝ) := 6192 - 48*h*(1-h)
def across (h : ℝ) := 6176 + 48*h*(1-h)

/-- Primitive for the two negative and two positive blocks of ranks. -/
def primitive (t y : ℝ) := 24*((1-t)*t*y+(3*t-2)*y^2/2-2*y^3/3)
theorem derivative (t y : ℝ) :
    HasDerivAt (primitive t) (24*(1+y-t)*(t-2*y)) y := by
  unfold primitive
  convert (((((hasDerivAt_id' y).const_mul ((1-t)*t)).add
    ((((hasDerivAt_id' y).pow 2).const_mul (3*t-2)).div_const 2)).sub
    ((((hasDerivAt_id' y).pow 3).const_mul 2).div_const 3)).const_mul 24) using 1
  ring

theorem endpoints (t : ℝ) :
    primitive t (t/2) - primitive t 0 = 6*t^2-5*t^3 ∧
    primitive t (t/2) - primitive t (t-1) = (2-t)^3 := by
  unfold primitive
  constructor <;> ring

theorem spacing (h : ℝ) :
    splitDensity h+splitDensity (1-h)+2*inside h+alt h+alt (1-h) = 6 ∧
    1028*splitDensity h+1028*splitDensity (1-h)+2064*inside h+1032*alt h+1032*alt (1-h) = 6184 ∧
    1040*splitDensity h+1040*splitDensity (1-h)+2048*inside h+1028*alt h+1028*alt (1-h) = across h ∧
    1000*splitDensity h+1048*splitDensity (1-h)+2072*inside h+1020*alt h+1044*alt (1-h) = outer h := by
  unfold inside alt splitDensity across outer
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem competitor (h : ℝ) : across h ≤ 6188 := by
  unfold across
  nlinarith [sq_nonneg (h-1/2)]

theorem peak (h : ℝ) (hl : 0 ≤ h) (hh : h ≤ 1) : outer h ≤ 6192 := by
  unfold outer
  nlinarith [mul_nonneg hl (sub_nonneg.mpr hh)]

theorem seed (h : ℝ) (hgood : h ≤ 0.0001 ∨ 0.9999 ≤ h) : 6191.995 ≤ outer h := by
  unfold outer
  rcases hgood with a | a <;> nlinarith [sq_nonneg h, sq_nonneg (1-h)]

theorem outside (h : ℝ) (hl : 0.05 ≤ h) (hr : h ≤ 0.95) : outer h ≤ 6189.72 := by
  unfold outer
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]

theorem common_rotation (a b c d u : ℝ) :
    (a+u)-(b+u)-(c+u)+(d+u) = a-b-c+d := by ring

theorem hold (h t v : ℝ) (hh : |h| ≤ 0.05) (ht : |t| ≤ 1000000)
    (hv : |v| ≤ 2/10^8) : |h+t*v| ≤ 0.07 := by
  have hm := mul_le_mul ht hv (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hm
  linarith [abs_add_le h (t*v)]

theorem late_power {u : ℝ} (hu : 0 ≤ u) (he : u ≤ 1 - 5/1000000)
    {n : ℕ} (hn : 3200000 ≤ n) : u^n < 1/40000 := by
  calc
    u^n ≤ u^(200000*16) := pow_le_pow_of_le_one hu (by linarith) hn
    _ = (u^200000)^16 := pow_mul _ _ _
    _ ≤ (1/2:ℝ)^16 := pow_le_pow_left₀ (pow_nonneg hu _) (dilution (by norm_num) hu he) _
    _ < _ := by norm_num

def floorRate (c : ℝ) := (1-3/10^7)*(1/2-c+6191.995/12288-6/10^7)

theorem consequences (c p wiring near erased : ℝ) (lo : 0.341 ≤ c)
    (grow : (1-5/1000000)*floorRate c < 1/2-c+p)
    (cap : p ≤ (6188+4*wiring)/12288+6/10^7)
    (band : p ≤ (6189.72+2.28*near)/12288+6/10^7)
    (blind : erased ≤ 6184/12288+6/10^7) :
    0.984 < wiring ∧ 0.972 < near ∧ 0.00064 < p-erased ∧
      (c ≤ 0.3417 → 6*c < 5*(p-3/32)) := by
  unfold floorRate at grow
  refine ⟨?_, ?_, ?_, fun _ => ?_⟩ <;> linarith

theorem founder_loss (p c : ℝ) (hi : p ≤ 6184/12288+6/10^7)
    (fee : 0.3413 ≤ c) : 5*(p-3/32) < 6*c := by linarith

theorem old_fee (p : ℝ) (hi : p ≤ 6192/12288+6/10^7) :
    5*(p-3/32) < 6*(1415/4096) := by linarith

theorem selection {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] V) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x : V)
    (symm : ∀ u v, B (A u) v = B u (A v))
    (diag : ∀ u, 0 ≤ B u u) (psd : ∀ u, 0 ≤ B u (A u))
    (T : ℕ → ℝ) (rep : ∀ i, T i = B x (power A i x))
    (start : T 0 = 1) (pos : ∀ i, 0 < T i)
    {n : ℕ} (late : 3200000 ≤ n) {c : ℝ} (lo : 0.341 ≤ c) (hi : c ≤ 0.346)
    (keep : 1/40000 * (floorRate c)^n ≤ T n)
    {p wiring near erased : ℝ} (mean : T (n+1)/T n = 1/2-c+p)
    (cap : p ≤ (6188+4*wiring)/12288+6/10^7)
    (band : p ≤ (6189.72+2.28*near)/12288+6/10^7)
    (blind : erased ≤ 6184/12288+6/10^7) :
    0.984 < wiring ∧ 0.972 < near ∧ 0.00064 < p-erased ∧
      (c ≤ 0.3417 → 6*c < 5*(p-3/32)) := by
  have mono : Monotone fun i => T (i+1)/T i := by
    apply monotone_nat_of_le_succ
    intro i
    apply step (pos i) (pos (i+1))
    intro a b
    rw [rep i, rep (i+1), rep (i+1+1)]
    exact moments A B symm diag psd x i a b
  apply consequences c p wiring near erased lo _ cap band blind
  rw [← mean]
  have hr : 0 < floorRate c := by unfold floorRate; linarith
  by_contra! rev
  have h := late_power (div_nonneg (div_nonneg (pos (n+1)).le (pos n).le) hr.le)
    ((div_le_iff₀ hr).mpr rev) late
  rw [div_pow] at h
  exact (not_lt_of_ge (keep.trans (history T start pos mono n))) ((div_lt_iff₀
    (pow_pos hr n)).mp h)

end
end KitTwine
