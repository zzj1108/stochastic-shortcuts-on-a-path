import Reduction
import Set26
import Mathlib.Data.Real.Sqrt
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace Packed
noncomputable section

def root (a b c : ℝ) := (Real.sqrt (b^2+4*a*c)-b)/(2*a)

private theorem root_ok {a b c : ℝ} (ha : 0<a) (hc : 0<c) :
    0<root a b c ∧ a*(root a b c)^2+b*root a b c-c=0 := by
  have ds := Real.sq_sqrt (show 0≤b^2+4*a*c by positivity)
  have g : b < Real.sqrt (b^2+4*a*c) := by
    nlinarith only [ds,Real.sqrt_nonneg (b^2+4*a*c),mul_pos ha hc]
  unfold root
  constructor
  · exact div_pos (sub_pos.mpr g) (by positivity)
  field_simp
  nlinarith only [ds]

private theorem sides {a b c x : ℝ} (ha : 0<a) (hc : 0<c) (hx : 0<x) :
    (a*x^2+b*x-c≤0 ↔ x≤root a b c) ∧ (0≤a*x^2+b*x-c ↔ root a b c≤x) := by
  obtain ⟨h,r⟩ := root_ok (b:=b) ha hc
  have id : a*x^2+b*x-c = (x-root a b c)*(a*(x+root a b c)+b) := by linarith only [r]
  have h1 : 0 < a*root a b c+b := by
    by_contra! H
    nlinarith only [hc,r,mul_nonpos_of_nonpos_of_nonneg H h.le]
  have hp : 0<a*(x+root a b c)+b := by nlinarith only [h1,mul_pos ha hx]
  rw [id]
  constructor
  · exact ⟨fun q=>le_of_not_gt fun s=>not_lt.mpr q (mul_pos (sub_pos.mpr s) hp),
      fun q=>mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr q) hp.le⟩
  · exact ⟨fun q=>le_of_not_gt fun s=>not_lt.mpr q (mul_neg_of_neg_of_pos (sub_neg.mpr s) hp),
      fun q=>mul_nonneg (sub_nonneg.mpr q) hp.le⟩

private theorem bracket {a b c l r : ℝ} (ha : 0<a) (hc : 0<c)
    (hl : 0<l) (hr : 0<r) (i : a*l^2+b*l-c<0) (j : 0<a*r^2+b*r-c) :
    l<root a b c ∧ root a b c<r :=
  ⟨lt_of_not_ge fun h=>not_le.mpr i ((sides ha hc hl).2.mpr h),
    lt_of_not_ge fun h=>not_le.mpr j ((sides ha hc hr).1.mpr h)⟩

def V0 : P := ⟨3238,3441,1183⟩
def V1 : P := ⟨3195,3650,1306⟩
def V2 : P := ⟨3158,3797,1415⟩
def V3 : P := ⟨3090,3916,1506⟩
def V4 : P := ⟨3047,3984,1546⟩
def V5 : P := ⟨3014,4029,1585⟩
def V6 : P := ⟨2963,4068,1609⟩
def V7 : P := ⟨2912,4107,1621⟩
def V8 : P := ⟨2861,4125,1632⟩
def V9 : P := ⟨2810,4159,1629⟩
def V10 : P := ⟨2795,4092,1634⟩
def V11 : P := ⟨2617,4024,1637⟩
def V12 : P := ⟨2364,3886,1641⟩
def r0 := root 123 (209) 43
def r1 := root 109 (147) 37
def r2 := root 91 (119) 68
def r3 := root 40 (68) 43
def r4 := root 39 (45) 33
def r5 := root 24 (39) 51
def r6 := root 12 (39) 51
def r7 := root 11 (18) 51
def r8 := root 2 (-33) 66
def r10 := root 3 (-68) 178
def r11 := root 4 (-138) 253

def lo := (17 - Real.sqrt 136)/3
def hi := (17 + Real.sqrt 136)/3
theorem middle : 3/2<lo ∧ lo<3 ∧ 3<hi ∧ hi<12 := by
  have s := Real.sq_sqrt (show (0:ℝ)≤136 by norm_num)
  have h : 11<Real.sqrt 136 := by nlinarith [Real.sqrt_nonneg 136]
  have k : Real.sqrt 136<12 := by nlinarith
  unfold lo hi
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

theorem crossing (x : ℝ) :
    (val V9 x ≤ val V8 x ↔ x≤lo ∨ hi≤x) ∧
    (val V8 x ≤ val V9 x ↔ lo≤x ∧ x≤hi) := by
  have s := Real.sq_sqrt (show (0:ℝ)≤136 by norm_num)
  have m : lo<hi := middle.2.1.trans middle.2.2.1
  have d : val V8 x-val V9 x=3*(x-lo)*(x-hi) := by
    norm_num [val,V8,V9,lo,hi];linarith only [s]
  have u : val V9 x ≤ val V8 x ↔ 0 ≤ val V8 x - val V9 x := sub_nonneg.symm
  have v : val V8 x ≤ val V9 x ↔ val V8 x - val V9 x ≤ 0 := sub_nonpos.symm
  rw [u,v,d,mul_assoc]
  rcases lt_trichotomy x lo with l|l|l
  · have p := mul_pos (by norm_num : (0:ℝ)<3) (mul_pos_of_neg_of_neg (sub_neg.mpr l) (sub_neg.mpr (l.trans m)))
    exact ⟨iff_of_true p.le (Or.inl l.le),iff_of_false (not_le.mpr p) (fun a=>not_le.mpr l a.1)⟩
  · subst x;simp [m.le]
  rcases lt_trichotomy x hi with h|h|h
  · have p := mul_neg_of_pos_of_neg (by norm_num : (0:ℝ)<3) (mul_neg_of_pos_of_neg (sub_pos.mpr l) (sub_neg.mpr h))
    exact ⟨iff_of_false (not_le.mpr p) (not_or.mpr ⟨not_le.mpr l,not_le.mpr h⟩),iff_of_true p.le ⟨l.le,h.le⟩⟩
  · subst x;simp [m.le]
  · have p := mul_pos (by norm_num : (0:ℝ)<3) (mul_pos (sub_pos.mpr l) (sub_pos.mpr h))
    exact ⟨iff_of_true p.le (Or.inr h.le),iff_of_false (not_le.mpr p) (fun a=>not_le.mpr h a.2)⟩

theorem brackets : (1/10<r0 ∧ r0<1/5) ∧ (1/5<r1 ∧ r1<3/10) ∧ (3/10<r2 ∧ r2<9/20) ∧ (9/20<r3 ∧ r3<1/2) ∧ (1/2<r4 ∧ r4<3/5) ∧ (3/5<r5 ∧ r5<9/10) ∧ (9/10<r6 ∧ r6<6/5) ∧ (6/5<r7 ∧ r7<3/2) ∧ (12<r8 ∧ r8<20) ∧ (20<r10 ∧ r10<30) ∧ (30<r11 ∧ r11<40) := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · unfold r0;apply bracket <;> norm_num
  · unfold r1;apply bracket <;> norm_num
  · unfold r2;apply bracket <;> norm_num
  · unfold r3;apply bracket <;> norm_num
  · unfold r4;apply bracket <;> norm_num
  · unfold r5;apply bracket <;> norm_num
  · unfold r6;apply bracket <;> norm_num
  · unfold r7;apply bracket <;> norm_num
  · unfold r8;apply bracket <;> norm_num
  · unfold r10;apply bracket <;> norm_num
  · unfold r11;apply bracket <;> norm_num

theorem compare0 {x : ℝ} (hx : 0<x) :
    (val V1 x ≤ val V0 x ↔ x≤r0) ∧ (val V0 x ≤ val V1 x ↔ r0≤x) := by
  have h := sides (a:=123) (b:=209) (c:=43) (by norm_num) (by norm_num) hx
  unfold r0
  rw [←h.1,←h.2]
  norm_num [val,V0,V1]
  constructor <;> constructor <;> intro k <;> linarith only [k]

theorem compare1 {x : ℝ} (hx : 0<x) :
    (val V2 x ≤ val V1 x ↔ x≤r1) ∧ (val V1 x ≤ val V2 x ↔ r1≤x) := by
  have h := sides (a:=109) (b:=147) (c:=37) (by norm_num) (by norm_num) hx
  unfold r1
  rw [←h.1,←h.2]
  norm_num [val,V1,V2]
  constructor <;> constructor <;> intro k <;> linarith only [k]

theorem compare2 {x : ℝ} (hx : 0<x) :
    (val V3 x ≤ val V2 x ↔ x≤r2) ∧ (val V2 x ≤ val V3 x ↔ r2≤x) := by
  have h := sides (a:=91) (b:=119) (c:=68) (by norm_num) (by norm_num) hx
  unfold r2
  rw [←h.1,←h.2]
  norm_num [val,V2,V3]
  constructor <;> constructor <;> intro k <;> linarith only [k]

theorem compare3 {x : ℝ} (hx : 0<x) :
    (val V4 x ≤ val V3 x ↔ x≤r3) ∧ (val V3 x ≤ val V4 x ↔ r3≤x) := by
  have h := sides (a:=40) (b:=68) (c:=43) (by norm_num) (by norm_num) hx
  unfold r3
  rw [←h.1,←h.2]
  norm_num [val,V3,V4]
  constructor <;> constructor <;> intro k <;> linarith only [k]

theorem compare4 {x : ℝ} (hx : 0<x) :
    (val V5 x ≤ val V4 x ↔ x≤r4) ∧ (val V4 x ≤ val V5 x ↔ r4≤x) := by
  have h := sides (a:=39) (b:=45) (c:=33) (by norm_num) (by norm_num) hx
  unfold r4
  rw [←h.1,←h.2]
  norm_num [val,V4,V5]
  constructor <;> constructor <;> intro k <;> linarith only [k]

theorem compare5 {x : ℝ} (hx : 0<x) :
    (val V6 x ≤ val V5 x ↔ x≤r5) ∧ (val V5 x ≤ val V6 x ↔ r5≤x) := by
  have h := sides (a:=24) (b:=39) (c:=51) (by norm_num) (by norm_num) hx
  unfold r5
  rw [←h.1,←h.2]
  norm_num [val,V5,V6]
  constructor <;> constructor <;> intro k <;> linarith only [k]

theorem compare6 {x : ℝ} (hx : 0<x) :
    (val V7 x ≤ val V6 x ↔ x≤r6) ∧ (val V6 x ≤ val V7 x ↔ r6≤x) := by
  have h := sides (a:=12) (b:=39) (c:=51) (by norm_num) (by norm_num) hx
  unfold r6
  rw [←h.1,←h.2]
  norm_num [val,V6,V7]
  constructor <;> constructor <;> intro k <;> linarith only [k]

theorem compare7 {x : ℝ} (hx : 0<x) :
    (val V8 x ≤ val V7 x ↔ x≤r7) ∧ (val V7 x ≤ val V8 x ↔ r7≤x) := by
  have h := sides (a:=11) (b:=18) (c:=51) (by norm_num) (by norm_num) hx
  unfold r7
  rw [←h.1,←h.2]
  norm_num [val,V7,V8]
  constructor <;> constructor <;> intro k <;> linarith only [k]

theorem compare8 {x : ℝ} (hx : 0<x) :
    (val V10 x ≤ val V8 x ↔ x≤r8) ∧ (val V8 x ≤ val V10 x ↔ r8≤x) := by
  have h := sides (a:=2) (b:=-33) (c:=66) (by norm_num) (by norm_num) hx
  unfold r8
  rw [←h.1,←h.2]
  norm_num [val,V8,V10]
  constructor <;> constructor <;> intro k <;> linarith only [k]

theorem compare10 {x : ℝ} (hx : 0<x) :
    (val V11 x ≤ val V10 x ↔ x≤r10) ∧ (val V10 x ≤ val V11 x ↔ r10≤x) := by
  have h := sides (a:=3) (b:=-68) (c:=178) (by norm_num) (by norm_num) hx
  unfold r10
  rw [←h.1,←h.2]
  norm_num [val,V10,V11]
  constructor <;> constructor <;> intro k <;> linarith only [k]

theorem compare11 {x : ℝ} (hx : 0<x) :
    (val V12 x ≤ val V11 x ↔ x≤r11) ∧ (val V11 x ≤ val V12 x ↔ r11≤x) := by
  have h := sides (a:=4) (b:=-138) (c:=253) (by norm_num) (by norm_num) hx
  unfold r11
  rw [←h.1,←h.2]
  norm_num [val,V11,V12]
  constructor <;> constructor <;> intro k <;> linarith only [k]
#print axioms brackets
#print axioms crossing
end
end Packed
