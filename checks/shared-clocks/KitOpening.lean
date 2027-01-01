import KitRouting

/-! KIT_OPENING.md. Site 1 is left. A timing mask is nonempty. The protected
edge and its external replays are certified separately by kit_opening.py. -/
namespace KitOpening
open KitRouting

-- Offsets to the first chosen local action. The L slots are 1,2,4 and
-- R slots 0,3,5 in a cycle with two possible entry states, 0 and 2.
def l0 (l : ℕ) := if l.testBit 0 then 1 else if l.testBit 1 then 2 else 4
def r0 (r : ℕ) := if r.testBit 0 then 0 else if r.testBit 1 then 3 else 5
def l2 (l : ℕ) := if l.testBit 1 then 0 else if l.testBit 2 then 2 else 5
def r2 (r : ℕ) := if r.testBit 1 then 1 else if r.testBit 2 then 3 else 4

def safe (l r : ℕ) := decide (l0 l < r0 r ∧ l2 l < r2 r)
def masks := (List.range 7).map (· + 1)
def count (p : ℕ → ℕ → Bool) :=
  (masks.map fun l => (masks.filter fun r => p l r).length).sum

theorem timing :
    count safe = 14 ∧ count (fun l r => decide (r0 r < l0 l ∧ r2 r < l2 l)) = 10 ∧
    count (fun l r => decide (r0 r < l0 l ∧ l2 l < r2 r)) = 20 ∧
    count (fun l r => decide (l0 l < r0 r ∧ r2 r < l2 l)) = 5 ∧
    safe 7 7 = false ∧ safe 7 6 = true := by decide +kernel

-- After latching the two first states, their recurrences interleave.
theorem repeated (s r n : ℕ) (h : s < r) (u : r < 6) :
    s + 6*n < r + 6*n ∧ r + 6*n < s + 6*(n+1) := by omega

-- An early sample receives the same zero whether or not a pulse is due.
def heard (early : Bool) (m : ℕ) := if early then 0 else m

theorem no_early_decoder (decode : ℕ → ℕ) :
    ¬ (decode (heard true 0) = 0 ∧ decode (heard true 1) = 1) := by
  simp only [heard, ite_true]
  omega

theorem left_code (u v : ℕ) (hu : u ≤ 1) (hv : v ≤ 1) :
    18 / 2^(5-u) % 2 = u ∧ 18 / 2^(3-(2*v+u)) % 2 = (1-u)*v := by
  have h : u = 0 ∨ u = 1 := by omega
  have g : v = 0 ∨ v = 1 := by omega
  rcases h with rfl|rfl <;> rcases g with rfl|rfl <;> decide

-- BEGIN OPENINGS
def a210 : List Bill := [
  (10659, 6730, 7805, 4934), (10491, 6574, 7745, 4886), (11343, 6982, 7193, 4394), (11343, 6982, 7193, 4394),
  (10659, 6730, 9209, 6206), (10491, 6574, 9029, 6050), (12627, 8254, 10085, 6782), (12423, 8098, 10001, 6698),
  (13239, 8530, 9029, 5834), (13239, 8530, 9029, 5834), (11343, 6982, 7193, 4394), (11343, 6982, 7193, 4394),
  (15567, 10606, 12281, 8546), (15363, 10450, 12173, 8462), (16143, 10882, 11729, 8018), (16143, 10882, 11729, 8018)]

def a211 : List Bill := [
  (769, 518, 983, 551), (757, 506, 983, 551), (769, 506, 695, 323), (769, 506, 695, 323),
  (769, 518, 1331, 875), (757, 506, 1295, 815), (913, 650, 1391, 887), (901, 614, 1391, 887),
  (913, 614, 983, 551), (913, 614, 983, 551), (769, 506, 695, 323), (769, 506, 695, 323),
  (1129, 818, 1691, 1115), (1105, 782, 1691, 1115), (1129, 782, 1391, 887), (1129, 782, 1391, 887)]

def a220 : List Bill := [
  (10659, 6730, 7805, 4934), (10659, 6730, 7637, 4850), (11343, 6982, 7193, 4394), (11175, 6910, 6965, 4178),
  (10659, 6730, 9209, 6206), (10659, 6730, 9209, 6206), (12627, 8254, 10085, 6782), (12627, 8254, 10001, 6698),
  (13239, 8530, 9029, 5834), (13119, 8446, 8765, 5678), (11343, 6982, 7193, 4394), (11175, 6910, 6965, 4178),
  (15567, 10606, 12281, 8546), (15567, 10606, 12281, 8462), (16143, 10882, 11729, 8018), (16047, 10798, 11561, 7862)]

def a221 : List Bill := [
  (769, 518, 983, 551), (769, 518, 959, 527), (769, 506, 695, 323), (745, 494, 683, 311),
  (769, 518, 1331, 875), (769, 518, 1331, 875), (913, 650, 1391, 887), (913, 650, 1367, 863),
  (913, 614, 983, 551), (901, 614, 959, 527), (769, 506, 695, 323), (745, 494, 683, 311),
  (1129, 818, 1691, 1115), (1129, 818, 1655, 1091), (1129, 782, 1391, 887), (1105, 782, 1367, 863)]

def a410 : List Bill := [
  (10659, 6730, 7805, 4934), (10275, 6358, 7649, 4802), (11343, 6982, 7193, 4394), (11343, 6982, 7193, 4394),
  (10659, 6730, 9209, 6206), (10275, 6358, 8849, 5906), (12627, 8254, 10085, 6782), (12255, 7990, 9917, 6674),
  (13239, 8530, 9029, 5834), (13239, 8530, 9029, 5834), (11343, 6982, 7193, 4394), (11343, 6982, 7193, 4394),
  (15567, 10606, 12281, 8546), (15195, 10342, 12113, 8438), (16143, 10882, 11729, 8018), (16143, 10882, 11729, 8018)]

def a411 : List Bill := [
  (769, 518, 983, 551), (745, 506, 983, 551), (769, 506, 695, 323), (769, 506, 695, 323),
  (769, 518, 1331, 875), (745, 506, 1259, 815), (913, 650, 1391, 887), (877, 614, 1391, 887),
  (913, 614, 983, 551), (913, 614, 983, 551), (769, 506, 695, 323), (769, 506, 695, 323),
  (1129, 818, 1691, 1115), (1093, 782, 1691, 1115), (1129, 782, 1391, 887), (1129, 782, 1391, 887)]

def a420 : List Bill := [
  (10659, 6730, 7805, 4934), (10659, 6730, 7469, 4682), (11343, 6982, 7193, 4394), (10887, 6658, 6845, 4010),
  (10659, 6730, 9209, 6206), (10659, 6730, 9209, 6206), (12627, 8254, 10085, 6782), (12627, 8254, 9833, 6530),
  (13239, 8530, 9029, 5834), (12867, 8278, 8537, 5438), (11343, 6982, 7193, 4394), (10887, 6658, 6845, 4010),
  (15567, 10606, 12281, 8546), (15567, 10606, 12113, 8378), (16143, 10882, 11729, 8018), (15879, 10630, 11333, 7622)]

def a421 : List Bill := [
  (769, 518, 983, 551), (769, 518, 935, 515), (769, 506, 695, 323), (745, 482, 647, 287),
  (769, 518, 1331, 875), (769, 518, 1331, 875), (913, 650, 1391, 887), (913, 650, 1355, 851),
  (913, 614, 983, 551), (877, 590, 935, 515), (769, 506, 695, 323), (745, 482, 647, 287),
  (1129, 818, 1691, 1115), (1129, 818, 1631, 1067), (1129, 782, 1391, 887), (1081, 758, 1355, 851)]

def a610 : List Bill := [
  (10659, 6730, 7805, 4934), (10071, 6238, 7565, 4730), (11343, 6982, 7193, 4394), (11343, 6982, 7193, 4394),
  (10659, 6730, 9209, 6206), (10071, 6238, 8669, 5750), (12627, 8254, 10085, 6782), (12039, 7786, 9845, 6602),
  (13239, 8530, 9029, 5834), (13239, 8530, 9029, 5834), (11343, 6982, 7193, 4394), (11343, 6982, 7193, 4394),
  (15567, 10606, 12281, 8546), (14979, 10138, 12017, 8366), (16143, 10882, 11729, 8018), (16143, 10882, 11729, 8018)]

def a611 : List Bill := [
  (769, 518, 983, 551), (733, 482, 983, 551), (769, 506, 695, 323), (769, 506, 695, 323),
  (769, 518, 1331, 875), (733, 482, 1247, 815), (913, 650, 1391, 887), (877, 614, 1391, 887),
  (913, 614, 983, 551), (913, 614, 983, 551), (769, 506, 695, 323), (769, 506, 695, 323),
  (1129, 818, 1691, 1115), (1081, 782, 1691, 1115), (1129, 782, 1391, 887), (1129, 782, 1391, 887)]

def a620 : List Bill := [
  (10659, 6730, 7805, 4934), (10659, 6730, 7469, 4682), (11343, 6982, 7193, 4394), (10767, 6478, 6581, 3926),
  (10659, 6730, 9209, 6206), (10659, 6730, 9209, 6206), (12627, 8254, 10085, 6782), (12627, 8254, 9833, 6530),
  (13239, 8530, 9029, 5834), (12615, 8026, 8453, 5366), (11343, 6982, 7193, 4394), (10767, 6478, 6581, 3926),
  (15567, 10606, 12281, 8546), (15567, 10606, 11945, 8294), (16143, 10882, 11729, 8018), (15591, 10378, 11213, 7550)]

def a621 : List Bill := [
  (769, 518, 983, 551), (769, 518, 887, 491), (769, 506, 695, 323), (733, 482, 623, 263),
  (769, 518, 1331, 875), (769, 518, 1331, 875), (913, 650, 1391, 887), (913, 650, 1319, 827),
  (913, 614, 983, 551), (877, 590, 887, 491), (769, 506, 695, 323), (733, 482, 623, 263),
  (1129, 818, 1691, 1115), (1129, 818, 1607, 1055), (1129, 782, 1391, 887), (1081, 758, 1319, 827)]

def a810 : List Bill := [
  (10659, 6730, 7805, 4934), (9903, 6130, 7481, 4694), (11343, 6982, 7193, 4394), (11295, 6982, 7145, 4394),
  (10659, 6730, 9209, 6206), (9903, 6130, 8477, 5606), (12627, 8254, 10085, 6782), (11835, 7654, 9737, 6530),
  (13239, 8530, 9029, 5834), (13239, 8530, 9029, 5834), (11343, 6982, 7193, 4394), (11343, 6982, 7193, 4394),
  (15567, 10606, 12281, 8546), (14775, 10006, 11933, 8294), (16143, 10882, 11729, 8018), (16131, 10882, 11717, 8018)]

def a811 : List Bill := [
  (769, 518, 983, 551), (709, 482, 983, 551), (769, 506, 695, 323), (769, 506, 695, 323),
  (769, 518, 1331, 875), (709, 482, 1211, 755), (913, 650, 1391, 887), (853, 590, 1391, 887),
  (913, 614, 983, 551), (913, 614, 983, 551), (769, 506, 695, 323), (769, 506, 695, 323),
  (1129, 818, 1691, 1115), (1069, 758, 1691, 1115), (1129, 782, 1391, 887), (1129, 782, 1391, 887)]

def a820 : List Bill := [
  (10659, 6730, 7805, 4934), (10659, 6730, 7385, 4598), (11343, 6982, 7193, 4394), (10515, 6418, 6353, 3722),
  (10659, 6730, 9209, 6206), (10659, 6730, 9209, 6206), (12627, 8254, 10085, 6782), (12627, 8254, 9665, 6446),
  (13239, 8530, 9029, 5834), (12519, 7954, 8285, 5222), (11343, 6982, 7193, 4394), (10515, 6418, 6353, 3722),
  (15567, 10606, 12281, 8546), (15567, 10606, 11945, 8210), (16143, 10882, 11729, 8018), (15471, 10306, 10949, 7406)]

def a821 : List Bill := [
  (769, 518, 983, 551), (769, 518, 863, 455), (769, 506, 695, 323), (709, 458, 599, 239),
  (769, 518, 1331, 875), (769, 518, 1331, 875), (913, 650, 1391, 887), (913, 650, 1295, 791),
  (913, 614, 983, 551), (853, 578, 863, 455), (769, 506, 695, 323), (709, 458, 599, 239),
  (1129, 818, 1691, 1115), (1129, 818, 1559, 1019), (1129, 782, 1391, 887), (1069, 746, 1295, 791)]

def a1010 : List Bill := [
  (10659, 6730, 7805, 4934), (9687, 5902, 7409, 4598), (11343, 6982, 7193, 4394), (11283, 6970, 7133, 4382),
  (10659, 6730, 9209, 6206), (9687, 5902, 8309, 5450), (12627, 8254, 10085, 6782), (11667, 7522, 9677, 6482),
  (13239, 8530, 9029, 5834), (13239, 8530, 9029, 5834), (11343, 6982, 7193, 4394), (11343, 6982, 7193, 4394),
  (15567, 10606, 12281, 8546), (14607, 9874, 11849, 8246), (16143, 10882, 11729, 8018), (16083, 10858, 11669, 7994)]

def a1011 : List Bill := [
  (769, 518, 983, 551), (709, 482, 983, 551), (769, 506, 695, 323), (769, 506, 695, 323),
  (769, 518, 1331, 875), (709, 482, 1175, 743), (913, 650, 1391, 887), (841, 578, 1391, 887),
  (913, 614, 983, 551), (913, 614, 983, 551), (769, 506, 695, 323), (769, 506, 695, 323),
  (1129, 818, 1691, 1115), (1045, 746, 1691, 1115), (1129, 782, 1391, 887), (1129, 782, 1391, 887)]

def a1020 : List Bill := [
  (10659, 6730, 7805, 4934), (10659, 6730, 7217, 4514), (11343, 6982, 7193, 4394), (10263, 6178, 6269, 3650),
  (10659, 6730, 9209, 6206), (10659, 6730, 9209, 6206), (12627, 8254, 10085, 6782), (12627, 8254, 9497, 6362),
  (13239, 8530, 9029, 5834), (12351, 7798, 8057, 5078), (11343, 6982, 7193, 4394), (10263, 6178, 6269, 3650),
  (15567, 10606, 12281, 8546), (15567, 10606, 11861, 8210), (16143, 10882, 11729, 8018), (15219, 10150, 10721, 7262)]

def a1021 : List Bill := [
  (769, 518, 983, 551), (769, 518, 851, 443), (769, 506, 695, 323), (709, 446, 551, 215),
  (769, 518, 1331, 875), (769, 518, 1331, 875), (913, 650, 1391, 887), (913, 650, 1271, 779),
  (913, 614, 983, 551), (829, 554, 851, 443), (769, 506, 695, 323), (709, 446, 551, 215),
  (1129, 818, 1691, 1115), (1129, 818, 1535, 995), (1129, 782, 1391, 887), (1045, 722, 1271, 779)]
-- END OPENINGS

def cue (a : List Bill) (left timely : Bool) (z u v : ℕ) : Bill :=
  let m := z / 2^(5-(if left then u else v)) % 2
  let w := z / 2^(3-(2*(if left then v else u)+heard (!timely) m)) % 2
  a.getD (8*u+4*v+2*w+m) (0,0,0,0)

def part (a : List Bill) (left timely : Bool) (z : ℕ) : Bill :=
  let f := cue a left timely z
  plus (plus (f 0 0) (f 0 1)) (plus (f 1 0) (f 1 1))

def ok (left t u : Bool) (C H z : ℕ) (b : Bill) :=
  let (c,d,g,h) := b
  decide (81000 ≤ c+d ∧ c+d ≤ 95000 ∧ 59000 ≤ g+h ∧ g+h ≤ 74000 ∧
    7076 ≤ d ∧ 7076+c ≤ g+h ∧ d+2768 < c ∧
    (if left && t && u && z == 18 then c+d = C ∧ g+h = H else g+h+84 ≤ H) ∧
    (z < 16 → g+h ≤ 71924))

def trial (a b : List Bill) (left : Bool) (C H : ℕ) :=
  (a.length == 16) && (b.length == 16) && (List.range 64).all fun z =>
    let a0 := part a left false z
    let a1 := part a left true z
    let b0 := part b left false z
    let b1 := part b left true z
    ok left false false C H z (plus a0 b0) &&
    ok left false true C H z (plus a0 b1) &&
    ok left true false C H z (plus a1 b0) &&
    ok left true true C H z (plus a1 b1)

def both (a b c d : List Bill) (C H : ℕ) :=
  trial a b true C H && trial c d false C H

set_option maxHeartbeats 4000000 in
theorem fee2 : both a210 a211 a220 a221 92116 73256 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem fee4 : both a410 a411 a420 a421 91828 73172 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem fee6 : both a610 a611 a620 a621 91396 73004 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem fee8 : both a810 a811 a820 a821 91024 72848 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem fee10 : both a1010 a1011 a1020 a1021 90688 72716 = true := by decide +kernel

-- z + 64*left + 128*l + 1024*r, with 0 <= z < 64.
def valid (i : ℕ) : Prop := i < 8192 ∧ 0 < i/128%8 ∧ 0 < i/1024%8

theorem reach_opening (mass : ℕ → ℕ → ℝ) (start : 0 < mass 0 8064)
    (retain : ∀ n i, 0 < mass n i → 0 < mass (n+1) i)
    (flip : ∀ n i j, j < 13 → valid (i ^^^ 2^j) →
      0 < mass n i → 0 < mass (n+1) (i ^^^ 2^j)) :
    ∀ n ≥ 4, 0 < mass n 7122 := by
  intro n h
  induction n,h using Nat.le_induction with
  | base =>
    have a : 0 < mass 1 8066 := flip 0 8064 1 (by decide) (by unfold valid; decide) start
    have b : 0 < mass 2 8082 := flip 1 8066 4 (by decide) (by unfold valid; decide) a
    have c : 0 < mass 3 8146 := flip 2 8082 6 (by decide) (by unfold valid; decide) b
    exact flip 3 8146 10 (by decide) (by unfold valid; decide) c
  | succ n h ih => exact retain n _ ih

-- Adapt the existing ticket bounds to the smaller gap and 13 controller loci.
theorem margin {p C H c h : ℝ} (hp : 999/1000 ≤ p) (ht : p ≤ 1)
    (c0 : 81000 ≤ C) (c1 : C ≤ 95000) (h1 : H ≤ 74000)
    (cc : c ≤ 95000) (gap : h+84 ≤ H) :
    1200 * pool p c h ≤ 1199 * pool p C H := by
  have p0 : 0 ≤ p := by linarith
  have u := sub_nonneg.mpr ht
  have d : 69 ≤ (C-c)*(1-p)+(H-h)*p := by
    nlinarith only [hp,mul_nonneg (show 0 ≤ C-c+14000 by linarith) u,
      mul_nonneg (show 0 ≤ H-h-84 by linarith) p0]
  have z : 68 ≤ pool p C H - pool p c h := by
    unfold pool
    nlinarith only [hp,mul_nonneg p0 (sub_nonneg.mpr d)]
  have bound : pool p C H ≤ 75000 := by
    unfold pool
    nlinarith only [hp,ht,mul_nonneg (sub_nonneg.mpr c1) (mul_nonneg p0 u),
      mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg p), sq_nonneg (1-p)]
  linarith

-- x is the share of policies in the top set and y its post-mutation share.
-- At most thirteen controller-bit mutations per ticket can take a winner outside.
theorem opening_step {x y D W R μ : ℝ} (hx : 0 ≤ x) (ht : x ≤ 1)
    (hy : 0 ≤ y) (hw : 0 < W) (hu : μ ≤ 1/1000000)
    (other : 1200*R ≤ 1199*W) (mix : D = x*W+(1-x)*R)
    (keep : (1-13*μ)*x*W ≤ y*D) :
    min (49/50) ((1+1/1000000)*x) ≤ y := by
  have h : 1200*D ≤ (1199+x)*W := by
    nlinarith only [mix,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr other)]
  have l : 1200*(1-13*μ)*x ≤ y*(1199+x) := by
    apply le_of_mul_le_mul_right _ hw
    nlinarith only [keep, mul_nonneg hy (sub_nonneg.mpr h)]
  rcases le_total (49/50) y with hi|lo
  · exact min_le_of_left_le hi
  · apply min_le_of_right_le
    nlinarith only [l,hx,mul_nonneg hx (sub_nonneg.mpr hu), mul_nonneg hx (sub_nonneg.mpr lo)]

def OpeningRound (μ p x y : ℝ) : Prop :=
  ∃ C H c h : ℝ, 81000 ≤ C ∧ C ≤ 95000 ∧ 59000 ≤ H ∧ H ≤ 74000 ∧
    c ≤ 95000 ∧ h+84 ≤ H ∧
    (1-13*μ)*x*pool p C H ≤ y*(x*pool p C H + (1-x)*pool p c h)

theorem selection {μ : ℝ} (hm : 0 < μ) (hu : μ ≤ 1/1000000)
    (p x : ℕ → ℝ) (start : p 0 = 0)
    (hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (hx : ∀ n, 0 ≤ x n ∧ x n ≤ 1)
    (present : ∀ n ≥ 4, 0 < x n)
    (sell : ∀ n, SellerRound μ (p n) (p (n+1)))
    (buy : ∀ n, OpeningRound μ (p n) (x n) (x (n+1))) :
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
    exact sellerStep u v hm.le (by linarith : μ ≤ 1/200000) (lift u v g j (by linarith) hi)
  obtain ⟨N,hN⟩ := eventual seed (by norm_num) (by norm_num) a
  let m := max N 4
  have b : ∀ n, m ≤ n → min (49/50) ((1+1/1000000)*x n) ≤ x (n+1) := by
    intro n h
    obtain ⟨C,H,c,k,l,r,ll,rr,w,g,keep⟩ := buy n
    obtain ⟨u,v⟩ := hp n
    have pos := (budget u v l r ll rr).1
    have gap := margin (hN n ((le_max_left _ _).trans h)) v l r rr w g
    exact opening_step (hx n).1 (hx n).2 (hx (n+1)).1 (by linarith) hu gap rfl keep
  obtain ⟨M,hM⟩ := eventual (present m (le_max_right _ _)) (by norm_num) (by norm_num) b
  exact ⟨max N M, fun n h => ⟨hN n ((le_max_left _ _).trans h),hM n ((le_max_right _ _).trans h)⟩⟩

theorem informed_silent {p fa aa : ℝ} (hp : 0 ≤ p) (ht : p ≤ 1)
    (lf : fa ≤ 2794) (la : aa ≤ 2063) : p*(1-p)*fa+p^2*aa ≤ 2063 := by
  have u := sub_nonneg.mpr ht
  have v := mul_nonneg hp u
  nlinarith only [mul_nonneg v (sub_nonneg.mpr lf),
    mul_nonneg (sq_nonneg p) (sub_nonneg.mpr la),u,v]

theorem more_work {p x fa aa : ℝ} (hp : 999/1000 ≤ p) (ht : p ≤ 1)
    (hx : 49/50 ≤ x) (lu : x ≤ 1) (lf : 0 ≤ fa) (la : 1561 ≤ aa) :
    2069 < p*(1-p)*fa+p^2*(x*2084+(1-x)*aa) := by
  have v : 0 ≤ p*(1-p)*fa := mul_nonneg (mul_nonneg (by linarith) (by linarith)) lf
  have w : 20735/10 ≤ x*2084+(1-x)*aa := by
    nlinarith only [hx,mul_nonneg (sub_nonneg.mpr lu) (sub_nonneg.mpr la)]
  have pp : (999/1000:ℝ)^2 ≤ p^2 := by nlinarith
  nlinarith only [v,pp,mul_nonneg (sq_nonneg p) (sub_nonneg.mpr w)]

end KitOpening
