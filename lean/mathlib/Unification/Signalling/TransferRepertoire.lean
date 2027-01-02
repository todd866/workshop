import Unification.Signalling.TransferFrequency

namespace Unification.Signalling.TransferRepertoire

-- Contract two zero-sum rows against conditional second moments for an
-- ordered pair of trigger stocks. p,q and u,v are the rows' entries at
-- the two trigger positions, rest is their dot product on the other 20.
theorem asymmetricContraction (p q u v rest a b c d e f g : Int) :
    a*(p*u) + b*(q*v) + c*(p*v + q*u) +
      d*(p*(-u-v) + (-p-q)*u) + e*(q*(-u-v) + (-p-q)*v) +
      f*rest + g*((-p-q)*(-u-v) - rest) =
    a*(p*u) + b*(q*v) + c*(p*v + q*u) -
      d*(p*(u+v) + u*(p+q)) - e*(q*(u+v) + v*(p+q)) +
      f*rest + g*((p+q)*(u+v) - rest) := by grind

def sum (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | n + 1 => sum n f + f n

theorem sum_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ i, i < n → f i = g i) : sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sum]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sum_zero (n : Nat) (f : Nat → Int)
    (h : ∀ i, i < n → f i = 0) : sum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sum]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]
    omega

theorem sum_add (n : Nat) (f g : Nat → Int) :
    sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sum, ih]
    omega

theorem sum_sub (n : Nat) (f g : Nat → Int) :
    sum n (fun i => f i - g i) = sum n f - sum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sum, ih]
    omega

theorem sum_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sum n (fun i => c * f i) = c * sum n f := by
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih =>
    simp only [sum, ih]
    grind

theorem sum_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sum n (fun i => f i * c) = sum n f * c := by
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih =>
    simp only [sum, ih]
    grind

theorem sum_comm (n m : Nat) (f : Nat → Nat → Int) :
    sum n (fun i => sum m (fun j => f i j)) =
    sum m (fun j => sum n (fun i => f i j)) := by
  induction n with
  | zero =>
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [sum] at ih ⊢
      omega
  | succ n ih =>
    simp only [sum]
    rw [sum_add, ih]

def dot (n : Nat) (x y : Nat → Int) : Int :=
  sum n (fun i => x i * y i)

def quad (n : Nat) (m : Nat → Nat → Int) (x : Nat → Int) : Int :=
  sum n (fun i => sum n (fun j => x i * m i j * x j))

def bilin (n : Nat) (m : Nat → Nat → Int) (x y : Nat → Int) : Int :=
  sum n (fun i => sum n (fun j => x i * m i j * y j))

def matVec (n : Nat) (m : Nat → Nat → Int) (x : Nat → Int) (i : Nat) : Int :=
  sum n (fun j => m i j * x j)

-- Twice the quadratic potential F(p) = h·p + p^T M p / 2, scaled to Int.
def potential2 (n : Nat) (h : Nat → Int) (m : Nat → Nat → Int) (p : Nat → Int) : Int :=
  2 * dot n h p + quad n m p

theorem bilin_symm (n : Nat) (m : Nat → Nat → Int) (x y : Nat → Int)
    (sym : ∀ i j, i < n → j < n → m i j = m j i) :
    bilin n m x y = bilin n m y x := by
  unfold bilin
  rw [sum_comm]
  apply sum_congr; intro i hi
  apply sum_congr; intro j hj
  have h := sym j i hj hi
  grind

theorem bilin_eq_dot_matVec (n : Nat) (m : Nat → Nat → Int) (x y : Nat → Int) :
    bilin n m x y = dot n x (matVec n m y) := by
  unfold bilin dot matVec
  apply sum_congr; intro i _
  have h : sum n (fun j => x i * m i j * y j) =
      sum n (fun j => x i * (m i j * y j)) := by
    apply sum_congr; intro j _; grind
  rw [h, sum_mul_left]

theorem quad_add (n : Nat) (m : Nat → Nat → Int) (p d : Nat → Int)
    (sym : ∀ i j, i < n → j < n → m i j = m j i) :
    quad n m (fun i => p i + d i) =
    quad n m p + 2 * bilin n m d p + quad n m d := by
  have h1 : quad n m (fun i => p i + d i) =
      quad n m p + bilin n m p d + bilin n m d p + quad n m d := by
    unfold quad bilin
    have e1 : ∀ i, sum n (fun j => (p i + d i) * m i j * (p j + d j)) =
        sum n (fun j => (p i * m i j * p j + p i * m i j * d j) +
          (d i * m i j * p j + d i * m i j * d j)) := by
      intro i
      apply sum_congr; intro j _; grind
    have e2 : sum n (fun i => sum n (fun j => (p i + d i) * m i j * (p j + d j))) =
        sum n (fun i => (sum n (fun j => p i * m i j * p j) +
            sum n (fun j => p i * m i j * d j)) +
          (sum n (fun j => d i * m i j * p j) +
            sum n (fun j => d i * m i j * d j))) := by
      apply sum_congr; intro i _
      rw [e1 i, sum_add, sum_add, sum_add]
    rw [e2, sum_add, sum_add, sum_add]
    omega
  rw [h1, bilin_symm n m p d sym]
  omega

-- Exact potential expansion for a symmetric matrix M.
theorem potentialStep (n : Nat) (h : Nat → Int) (m : Nat → Nat → Int)
    (p d : Nat → Int) (sym : ∀ i j, i < n → j < n → m i j = m j i) :
    potential2 n h m (fun i => p i + d i) - potential2 n h m p =
    2 * dot n d (fun i => h i + matVec n m p i) + quad n m d := by
  unfold potential2
  have hd : dot n h (fun i => p i + d i) = dot n h p + dot n d h := by
    unfold dot
    have e : sum n (fun i => h i * (p i + d i)) =
        sum n (fun i => h i * p i + d i * h i) := by
      apply sum_congr; intro i _; grind
    rw [e, sum_add]
  have hl : dot n d (fun i => h i + matVec n m p i) =
      dot n d h + bilin n m d p := by
    rw [bilin_eq_dot_matVec]
    unfold dot
    have e : sum n (fun i => d i * (h i + matVec n m p i)) =
        sum n (fun i => d i * h i + d i * matVec n m p i) := by
      apply sum_congr; intro i _; grind
    rw [e, sum_add]
  rw [hd, quad_add n m p d sym, hl]
  omega

-- Opposite displacements cancel the linear term.
theorem twoSidedPotential (n : Nat) (h : Nat → Int) (m : Nat → Nat → Int)
    (p d : Nat → Int) (sym : ∀ i j, i < n → j < n → m i j = m j i) :
    (potential2 n h m (fun i => p i + d i) - potential2 n h m p) +
    (potential2 n h m (fun i => p i - d i) - potential2 n h m p) =
    2 * quad n m d := by
  have hp := potentialStep n h m p d sym
  have hm := potentialStep n h m p (fun i => -d i) sym
  have heq : potential2 n h m (fun i => p i - d i) =
      potential2 n h m (fun i => p i + -d i) := by
    unfold potential2 dot quad
    have e1 : sum n (fun i => h i * (p i - d i)) =
        sum n (fun i => h i * (p i + -d i)) := by
      apply sum_congr; intro i _; grind
    have e2 : sum n (fun i => sum n (fun j => (p i - d i) * m i j * (p j - d j))) =
        sum n (fun i => sum n (fun j => (p i + -d i) * m i j * (p j + -d j))) := by
      apply sum_congr; intro i _; apply sum_congr; intro j _; grind
    rw [e1, e2]
  have hdot_neg : dot n (fun i => -d i) (fun i => h i + matVec n m p i) =
      -dot n d (fun i => h i + matVec n m p i) := by
    unfold dot
    have e : sum n (fun i => (-d i) * (h i + matVec n m p i)) =
        sum n (fun i => (-1) * (d i * (h i + matVec n m p i))) := by
      apply sum_congr; intro i _; grind
    rw [e, sum_mul_left]
    grind
  have hquad_neg : quad n m (fun i => -d i) = quad n m d := by
    unfold quad
    apply sum_congr; intro i _; apply sum_congr; intro j _; grind
  rw [heq, hp, hm, hdot_neg, hquad_neg]
  omega

-- Whenever d^T M d > 0, at least one side of p ± d strictly raises F.
theorem strictlyHigherPerturbation (n : Nat) (h : Nat → Int) (m : Nat → Nat → Int)
    (p d : Nat → Int) (sym : ∀ i j, i < n → j < n → m i j = m j i)
    (hpos : 0 < quad n m d) :
    potential2 n h m p < potential2 n h m (fun i => p i + d i) ∨
    potential2 n h m p < potential2 n h m (fun i => p i - d i) := by
  have heq := twoSidedPotential n h m p d sym
  omega

-- At a fixed point where two supported strategies tie (d · (h + M p) = 0),
-- both directions p + d and p - d strictly raise F when d^T M d > 0.
theorem equalScorePerturbation (n : Nat) (h : Nat → Int) (m : Nat → Nat → Int)
    (p d : Nat → Int) (sym : ∀ i j, i < n → j < n → m i j = m j i)
    (htie : dot n d (fun i => h i + matVec n m p i) = 0)
    (hpos : 0 < quad n m d) :
    potential2 n h m p < potential2 n h m (fun i => p i + d i) ∧
    potential2 n h m p < potential2 n h m (fun i => p i - d i) := by
  have hp := potentialStep n h m p d sym
  have htwo := twoSidedPotential n h m p d sym
  omega

end Unification.Signalling.TransferRepertoire
