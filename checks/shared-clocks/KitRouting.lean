import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! KIT_ROUTING.md. The 96 receipt rows are inputs from kit_routing.py.
The finite certificate, frequency comparisons and eventual bounds are exact. -/
namespace KitRouting

abbrev Bill := ℕ × ℕ × ℕ × ℕ

-- BEGIN BILLS
def t0 : List Bill := [
    (11428, 7248, 8788, 5485), (11428, 7248, 8788, 5485), (12112, 7488, 7888, 4717), (12112, 7488, 7888, 4717),
    (11428, 7248, 10540, 7081), (11428, 7248, 10540, 7081), (13540, 8904, 11476, 7669), (13540, 8904, 11476, 7669),
    (14152, 9144, 10012, 6385), (14152, 9144, 10012, 6385), (12112, 7488, 7888, 4717), (12112, 7488, 7888, 4717),
    (16696, 11424, 13972, 9661), (16696, 11424, 13972, 9661), (17272, 11664, 13120, 8905), (17272, 11664, 13120, 8905)]

def t2 : List Bill := [
    (11428, 7248, 8788, 5485), (11428, 7248, 8596, 5377), (12112, 7488, 7888, 4717), (11920, 7404, 7648, 4489),
    (11428, 7248, 10540, 7081), (11428, 7248, 10540, 7081), (13540, 8904, 11476, 7669), (13540, 8904, 11368, 7561),
    (14152, 9144, 10012, 6385), (14020, 9060, 9724, 6205), (12112, 7488, 7888, 4717), (11920, 7404, 7648, 4489),
    (16696, 11424, 13972, 9661), (16696, 11424, 13936, 9553), (17272, 11664, 13120, 8905), (17152, 11580, 12928, 8725)]

def work : List Bill := [
    (512, 365, 0, 0), (512, 356, 0, 0), (548, 299, 0, 0), (531, 284, 0, 0),
    (512, 500, 0, 0), (512, 500, 0, 0), (662, 560, 0, 0), (662, 551, 0, 0),
    (697, 448, 0, 0), (683, 434, 0, 0), (548, 299, 0, 0), (531, 284, 0, 0),
    (887, 741, 0, 0), (887, 731, 0, 0), (922, 673, 0, 0), (908, 659, 0, 0)]

def t4 : List Bill := [
    (11428, 7248, 8788, 5485), (11428, 7248, 8404, 5197), (12112, 7488, 7888, 4717), (11632, 7140, 7492, 4297),
    (11428, 7248, 10540, 7081), (11428, 7248, 10540, 7081), (13540, 8904, 11476, 7669), (13540, 8904, 11188, 7381),
    (14152, 9144, 10012, 6385), (13744, 8868, 9472, 5953), (12112, 7488, 7888, 4717), (11632, 7140, 7492, 4297),
    (16696, 11424, 13972, 9661), (16696, 11424, 13744, 9445), (17272, 11664, 13120, 8905), (16960, 11388, 12688, 8473)]

def t6 : List Bill := [
    (11428, 7248, 8788, 5485), (11428, 7248, 8356, 5173), (12112, 7488, 7888, 4717), (11500, 6960, 7204, 4189),
    (11428, 7248, 10540, 7081), (11428, 7248, 10540, 7081), (13540, 8904, 11476, 7669), (13540, 8904, 11152, 7357),
    (14152, 9144, 10012, 6385), (13492, 8616, 9340, 5857), (12112, 7488, 7888, 4717), (11500, 6960, 7204, 4189),
    (16696, 11424, 13972, 9661), (16696, 11424, 13552, 9349), (17272, 11664, 13120, 8905), (16672, 11136, 12532, 8377)]

def t8 : List Bill := [
    (11428, 7248, 8788, 5485), (11428, 7248, 8248, 5053), (12112, 7488, 7888, 4717), (11224, 6876, 6952, 3961),
    (11428, 7248, 10540, 7081), (11428, 7248, 10540, 7081), (13540, 8904, 11476, 7669), (13540, 8904, 10960, 7237),
    (14152, 9144, 10012, 6385), (13372, 8532, 9148, 5677), (12112, 7488, 7888, 4717), (11224, 6876, 6952, 3961),
    (16696, 11424, 13972, 9661), (16696, 11424, 13504, 9229), (17272, 11664, 13120, 8905), (16540, 11052, 12244, 8197)]

def t10 : List Bill := [
    (11428, 7248, 8788, 5485), (11428, 7248, 8068, 4957), (12112, 7488, 7888, 4717), (10972, 6624, 6820, 3865),
    (11428, 7248, 10540, 7081), (11428, 7248, 10540, 7081), (13540, 8904, 11476, 7669), (13540, 8904, 10768, 7141),
    (14152, 9144, 10012, 6385), (13180, 8352, 8908, 5521), (12112, 7488, 7888, 4717), (10972, 6624, 6820, 3865),
    (16696, 11424, 13972, 9661), (16696, 11424, 13396, 9205), (17272, 11664, 13120, 8905), (16264, 10872, 11992, 8041)]
-- END BILLS

def plus (x y : Bill) : Bill :=
  (x.1+y.1, x.2.1+y.2.1, x.2.2.1+y.2.2.1, x.2.2.2+y.2.2.2)

-- Binary word from left to right: s(0), s(1), r(00), r(01), r(10), r(11).
def atCue (t : List Bill) (z u v : ℕ) : Bill :=
  let m := z / 2^(5-v) % 2
  let w := z / 2^(3-(2*u+m)) % 2
  t.getD (8*u + 4*v + 2*w + m) (0,0,0,0)

def score (t : List Bill) (z : ℕ) : Bill :=
  plus (plus (atCue t z 0 0) (atCue t z 0 1))
       (plus (atCue t z 1 0) (atCue t z 1 1))

def top (fee z : ℕ) : Bool :=
  if fee == 0 then z == 20 || z == 40 else
  if fee ≤ 6 then z == 20 else z == 0 || z == 1 || z == 4 || z == 5

def test (fee C H z : ℕ) (b : Bill) : Bool :=
  let (c,d,g,h) := b
  decide (81000 ≤ c+d ∧ c+d ≤ 95000 ∧ 59000 ≤ g+h ∧ g+h ≤ 74000 ∧
    6500+576 ≤ d ∧ 6500+c+576 ≤ g+h ∧ d+2768 < c ∧
    (if top fee z then c+d = C ∧ g+h = H else g+h+144 ≤ H))

def audit (t : List Bill) (fee C H : ℕ) : Bool :=
  (t.length == 16) && (List.range 64).all (fun z => test fee C H z (score t z))

set_option maxHeartbeats 2000000 in
theorem prices :
    audit t0 0 92536 73448 ∧ audit t2 2 92536 73088 ∧
    audit t4 4 92536 72428 ∧ audit t6 6 92536 72080 ∧
    audit t8 8 88768 71924 ∧ audit t10 10 88768 71924 := by
  decide +kernel

theorem entry {fee C H z : ℕ} {t : List Bill}
    (hc : audit t fee C H) (hz : z < 64) :
    test fee C H z (score t z) := by
  simp only [audit, Bool.and_eq_true, List.all_eq_true] at hc
  exact hc.2 z (List.mem_range.mpr hz)

theorem silentSteps :
    score t2 0 = (53704,35064,43312,28612) ∧ score t2 4 = score t2 0 ∧
    score t2 16 = (53704,35064,43276,28504) ∧
    score t2 20 = (55816,36720,44104,28984) ∧
    ([1,2,4,8,16,32] : List ℕ).all (fun z =>
      let b := score t2 z
      decide (b.2.2.1+b.2.2.2 ≤ 71924)) := by
  decide +kernel

-- Is a ticket earned by the A seller? FF and AF both pay (3344,576).
def pool (p C H : ℝ) := 3920*(1-p)+C*p*(1-p)+H*p^2
def tickets (p d H : ℝ) := (3344+d)*p*(1-p)+H*p^2

theorem balance (p c d H : ℝ) :
    tickets p d H - p*pool p (c+d) H =
      p*(1-p)*((d-576)*(1-p)+(H-c-576)*p) := by
  unfold pool tickets
  ring

theorem within (p c d H : ℝ) :
    tickets p d H - p*pool p (c+d) H =
      p*(1-p)*(d+2768-c)/2 +
      (p*(1-p)*(c+d+3920)/2+H*p^2-p*pool p (c+d) H) := by
  unfold tickets
  ring

theorem budget {p C H : ℝ} (hp : 0 ≤ p) (ht : p ≤ 1)
    (c : 81000 ≤ C) (c' : C ≤ 95000) (h : 59000 ≤ H) (h' : H ≤ 74000) :
    3920 ≤ pool p C H ∧ pool p C H ≤ 95000 := by
  have a := sub_nonneg.mpr ht
  have b := mul_nonneg hp a
  unfold pool
  constructor
  · nlinarith only [mul_nonneg (show 0 ≤ C-3920 by linarith) b,
      mul_nonneg (show 0 ≤ H-3920 by linarith) (sq_nonneg p)]
  · nlinarith only [a,mul_nonneg (sub_nonneg.mpr c') b,
      mul_nonneg (show 0 ≤ 95000-H by linarith) (sq_nonneg p)]

-- Every policy mix increases the share of A tickets before mutation.
theorem lift {p c d H : ℝ} (hp : 0 ≤ p) (ht : p ≤ 1)
    (a : 6500 ≤ d-576) (j : 6500 ≤ H-c-576)
    (pos : 0 < pool p (c+d) H) (cap : pool p (c+d) H ≤ 95000) :
    p + p*(1-p)/16 ≤ tickets p d H / pool p (c+d) H := by
  have pu := sub_nonneg.mpr ht
  have u := mul_nonneg hp pu
  have b : 6500 ≤ (d-576)*(1-p)+(H-c-576)*p := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr a) pu, mul_nonneg (sub_nonneg.mpr j) hp]
  rw [le_div_iff₀ pos]
  nlinarith only [balance p c d H, mul_nonneg u (sub_nonneg.mpr b),
    mul_nonneg u (sub_nonneg.mpr cap), u]

-- μ is the chance of flipping any one specified bit of the ticket.
theorem sellerStep {p r μ : ℝ} (hp : 0 ≤ p) (ht : p ≤ 1)
    (hm : 0 ≤ μ) (hu : μ ≤ 1/200000) (hr : p+p*(1-p)/16 ≤ r) :
    min (999/1000) ((1+1/100000)*p) ≤ μ+(1-2*μ)*r := by
  have h : (99999/100000)* (p+p*(1-p)/16) ≤ (1-2*μ)*r := by
    apply mul_le_mul (by linarith) hr _ (by linarith)
    exact add_nonneg hp (div_nonneg (mul_nonneg hp (sub_nonneg.mpr ht)) (by norm_num))
  rcases le_total p (999/1000) with hi|lo
  · apply min_le_of_right_le
    nlinarith only [h, hm, hp, mul_nonneg hp (sub_nonneg.mpr hi)]
  · apply min_le_of_left_le
    nlinarith only [h, hm, lo, mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr ht)]

-- Uniform over all six tariff cases, including tying policies.
theorem advantage {p C H c h : ℝ} (hp : 999/1000 ≤ p) (ht : p ≤ 1)
    (c0 : 81000 ≤ C) (c1 : C ≤ 95000) (h1 : H ≤ 74000)
    (cc : c ≤ 95000) (gap : h+144 ≤ H) :
    600 * pool p c h ≤ 599 * pool p C H := by
  have p0 : 0 ≤ p := by linarith
  have u := sub_nonneg.mpr ht
  have d : 129 ≤ (C-c)*(1-p)+(H-h)*p := by
    nlinarith only [hp,mul_nonneg (show 0 ≤ C-c+14000 by linarith) u,
      mul_nonneg (show 0 ≤ H-h-144 by linarith) p0]
  have z : 128 ≤ pool p C H - pool p c h := by
    unfold pool
    nlinarith only [hp,mul_nonneg p0 (sub_nonneg.mpr d)]
  have bound : pool p C H ≤ 75000 := by
    unfold pool
    nlinarith only [hp,ht,mul_nonneg (sub_nonneg.mpr c1) (mul_nonneg p0 u),
      mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg p), sq_nonneg (1-p)]
  linarith

-- x is the share of policies in the top set and y its post-mutation share.
-- At most six controller-bit mutations per ticket can take a winner outside.
theorem policyStep {x y D W R μ : ℝ} (hx : 0 ≤ x) (ht : x ≤ 1)
    (hy : 0 ≤ y) (hw : 0 < W) (hu : μ ≤ 1/200000)
    (other : 600*R ≤ 599*W) (mix : D = x*W+(1-x)*R)
    (keep : (1-6*μ)*x*W ≤ y*D) :
    min (49/50) ((1+1/1000000)*x) ≤ y := by
  have h : 600*D ≤ (599+x)*W := by
    nlinarith only [mix,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr other)]
  have l : 600*(1-6*μ)*x ≤ y*(599+x) := by
    apply le_of_mul_le_mul_right _ hw
    nlinarith only [keep, mul_nonneg hy (sub_nonneg.mpr h)]
  rcases le_total (49/50) y with hi|lo
  · exact min_le_of_left_le hi
  · apply min_le_of_right_le
    nlinarith only [l,hx,mul_nonneg hx (sub_nonneg.mpr hu), mul_nonneg hx (sub_nonneg.mpr lo)]

-- A persistent multiplicative increase below a barrier suffices. This
-- proof needs no assumption that frequencies have a limiting value.
theorem eventual {z : ℕ → ℝ} {b e : ℝ} {s : ℕ}
    (start : 0 < z s) (hb : 0 < b) (he : 0 < e)
    (up : ∀ n, s ≤ n → min b ((1+e)*z n) ≤ z (n+1)) :
    ∃ N : ℕ, ∀ n ≥ N, b ≤ z n := by
  let a := min b (z s)
  have ha : 0 < a := lt_min hb start
  have lo : ∀ k : ℕ, min b (a+k*(e*a)) ≤ z (s+k) := by
    intro k
    induction k with
    | zero => simpa using (min_le_of_right_le (min_le_right b (z s)) :
          min b a ≤ z s)
    | succ k ih =>
      refine le_trans ?_ (up (s+k) (by omega))
      refine le_min (min_le_left _ _) ?_
      rcases le_total b (a+k*(e*a)) with l|r
      · rw [min_eq_left l] at ih
        exact min_le_of_left_le (by nlinarith)
      · rw [min_eq_right r] at ih
        apply min_le_of_right_le
        push_cast
        have l : a ≤ z (s+k) := le_trans (le_add_of_nonneg_right (by positivity)) ih
        nlinarith only [ih,mul_nonneg he.le (sub_nonneg.mpr l)]
  obtain ⟨k,hk⟩ := exists_nat_gt (b/(e*a))
  rw [div_lt_iff₀ (mul_pos he ha)] at hk
  refine ⟨s+k, ?_⟩
  intro n h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ n by omega)
  have hkj : (k:ℝ) ≤ j := by exact_mod_cast (show k ≤ j by omega)
  have hbj : b ≤ a+j*(e*a) := by
    linarith [mul_le_mul_of_nonneg_right hkj (mul_pos he ha).le]
  simpa only [min_eq_left hbj] using lo j

-- Two one-bit mutations through 000100 can create 010100 from silence.
-- A positive unmutated copy can also retain 000000 or 010100.
theorem reach (mass : ℕ → ℕ → ℝ) (start : 0 < mass 0 0)
    (stay : ∀ n i, 0 < mass n i → 0 < mass (n+1) i)
    (flip : ∀ n i j, j < 6 → 0 < mass n i → 0 < mass (n+1) (i ^^^ 2^j)) :
    ∀ n ≥ 2, 0 < mass n 20 ∧ 0 < mass n 0 := by
  intro n h
  induction n, h using Nat.le_induction with
  | base =>
    have a : 0 < mass 1 4 := flip 0 0 2 (by decide) start
    exact ⟨flip 1 4 4 (by decide) a, stay 1 0 (stay 0 0 start)⟩
  | succ n _ ih => exact ⟨stay n 20 ih.1,stay n 0 ih.2⟩

-- Mixtures use the same four cue draws and 27 starts for every policy.
-- x is the combined frequency of the maximizing controller words.
def SellerRound (μ p q : ℝ) : Prop :=
  ∃ c d H : ℝ, 81000 ≤ c+d ∧ c+d ≤ 95000 ∧ 59000 ≤ H ∧ H ≤ 74000 ∧
    6500 ≤ d-576 ∧ 6500 ≤ H-c-576 ∧
    q = μ+(1-2*μ)*(tickets p d H / pool p (c+d) H)

def ControllerRound (μ p x y : ℝ) : Prop :=
  ∃ C H c h : ℝ, 81000 ≤ C ∧ C ≤ 95000 ∧ 59000 ≤ H ∧ H ≤ 74000 ∧
    c ≤ 95000 ∧ h+144 ≤ H ∧
    (1-6*μ)*x*pool p C H ≤ y*(x*pool p C H + (1-x)*pool p c h)

theorem selected {μ : ℝ} (hm : 0 < μ) (hu : μ ≤ 1/200000)
    (p x : ℕ → ℝ) (start : p 0 = 0)
    (hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (hx : ∀ n, 0 ≤ x n ∧ x n ≤ 1)
    (present : ∀ n ≥ 2, 0 < x n)
    (sell : ∀ n, SellerRound μ (p n) (p (n+1)))
    (buy : ∀ n, ControllerRound μ (p n) (x n) (x (n+1))) :
    ∃ N : ℕ, ∀ n ≥ N, 999/1000 ≤ p n ∧ 49/50 ≤ x n := by
  have seed : 0 < p 1 := by
    obtain ⟨c,d,H,_,_,_,_,_,_,eq⟩ := sell 0
    rw [start] at eq
    simpa [tickets] using (show 0 < p (0+1) by rw [eq]; simpa [tickets] using hm)
  have a : ∀ n, 1 ≤ n → min (999/1000) ((1+1/100000)*p n) ≤ p (n+1) := by
    intro n _
    obtain ⟨c,d,H,l,r,b,t,g,j,eq⟩ := sell n
    obtain ⟨u,v⟩ := hp n
    obtain ⟨lo,hi⟩ := budget u v l r b t
    rw [eq]
    exact sellerStep u v hm.le hu (lift u v g j (by linarith) hi)
  obtain ⟨N,hN⟩ := eventual seed (by norm_num) (by norm_num) a
  let m := max N 2
  have b : ∀ n, m ≤ n → min (49/50) ((1+1/1000000)*x n) ≤ x (n+1) := by
    intro n h
    obtain ⟨C,H,c,k,l,r,ll,rr,w,g,keep⟩ := buy n
    obtain ⟨u,v⟩ := hp n
    have pos := (budget u v l r ll rr).1
    have gap := advantage (hN n ((le_max_left _ _).trans h)) v l r rr w g
    exact policyStep (hx n).1 (hx n).2 (hx (n+1)).1 (by linarith) hu gap rfl keep
  obtain ⟨M,hM⟩ := eventual (present m (le_max_right _ _)) (by norm_num) (by norm_num) b
  exact ⟨max N M, fun n h => ⟨hN n ((le_max_left _ _).trans h),hM n ((le_max_right _ _).trans h)⟩⟩

-- Work is measured independently of the ticket objective. These are sums
-- over the 108 cue/phase trials. Only completed, post-maturity rounds count.
theorem silentCeiling {p fa aa : ℝ} (hp : 0 ≤ p) (ht : p ≤ 1)
    (lf : fa ≤ 2794) (la : aa ≤ 2054) : p*(1-p)*fa+p^2*aa ≤ 2054 := by
  have u := sub_nonneg.mpr ht
  have v := mul_nonneg hp u
  nlinarith only [mul_nonneg v (sub_nonneg.mpr lf),
    mul_nonneg (sq_nonneg p) (sub_nonneg.mpr la),u,v]

theorem extraWork {p x fa aa : ℝ} (hp : 999/1000 ≤ p) (ht : p ≤ 1)
    (hx : 49/50 ≤ x) (lu : x ≤ 1) (lf : 0 ≤ fa) (la : 1741 ≤ aa) :
    2083 < p*(1-p)*fa+p^2*(x*2095+(1-x)*aa) := by
  have v : 0 ≤ p*(1-p)*fa := mul_nonneg (mul_nonneg (by linarith) (by linarith)) lf
  have w : 20879/10 ≤ x*2095+(1-x)*aa := by
    nlinarith only [hx,mul_nonneg (sub_nonneg.mpr lu) (sub_nonneg.mpr la)]
  have pp : (999/1000:ℝ)^2 ≤ p^2 := by nlinarith
  nlinarith only [v,pp,mul_nonneg (sq_nonneg p) (sub_nonneg.mpr w)]

-- The first two slots of the work rows count FA and AA rounds at tariff 2.
theorem workTable :
    score work 20 = (2758,2095,0,0) ∧ score work 8 = (2794,2048,0,0) ∧
    (List.range 64).all (fun z => let b := score work z
      decide (1741 ≤ b.2.1 ∧ (z < 16 → b.1 ≤ 2794 ∧ b.2.1 ≤ 2054))) := by
  decide +kernel

-- The positive mass premises concern actual unnormalised reproduction
-- tickets, not an initial share for the eventual winner.
theorem fromSilence {μ : ℝ} (hm : 0 < μ) (hu : μ ≤ 1/200000)
    (p x D : ℕ → ℝ) (mass value : ℕ → ℕ → ℝ)
    (start : p 0 = 0) (init : mass 0 0 = 1)
    (hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (hx : ∀ n, 0 ≤ x n ∧ x n ≤ 1)
    (pos : ∀ n, 0 < D n) (earn : ∀ n i, 0 < value n i)
    (keep : ∀ n i, (1-6*μ)*mass n i*value n i ≤ mass (n+1) i*D n)
    (err : ∀ n i j, j < 6 →
      μ*mass n i*value n i ≤ mass (n+1) (i ^^^ 2^j)*D n)
    (member : ∀ n, mass n 0 ≤ x n ∨ mass n 20 ≤ x n)
    (sell : ∀ n, SellerRound μ (p n) (p (n+1)))
    (buy : ∀ n, ControllerRound μ (p n) (x n) (x (n+1))) :
    ∃ N : ℕ, ∀ n ≥ N, 999/1000 ≤ p n ∧ 49/50 ≤ x n := by
  have stay : ∀ n i, 0 < mass n i → 0 < mass (n+1) i := by
    intro n i hi
    apply pos_of_mul_pos_left _ (pos n).le
    exact lt_of_lt_of_le (mul_pos (mul_pos (by linarith) hi) (earn n i)) (keep n i)
  have flip : ∀ n i j, j < 6 → 0 < mass n i → 0 < mass (n+1) (i ^^^ 2^j) := by
    intro n i j hj hi
    apply pos_of_mul_pos_left _ (pos n).le
    exact lt_of_lt_of_le (mul_pos (mul_pos hm hi) (earn n i)) (err n i j hj)
  apply selected hm hu p x start hp hx _ sell buy
  intro n hn
  obtain ⟨a,b⟩ := reach mass (by rw [init]; norm_num) stay flip n hn
  exact (member n).elim (fun l => b.trans_le l) (fun l => a.trans_le l)

end KitRouting
