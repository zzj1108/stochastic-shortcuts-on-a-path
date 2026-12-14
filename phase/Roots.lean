import Hull18
import Mathlib.Data.Real.Sqrt
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
namespace Packed
open Finset

noncomputable section
def root (a b c : ℝ) := (Real.sqrt (b^2+4*a*c)-b)/(2*a)

private theorem root_ok {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    0<root a b c ∧ a*(root a b c)^2+b*root a b c-c=0 := by
  have ds := Real.sq_sqrt (show 0≤b^2+4*a*c by positivity)
  have g : b < Real.sqrt (b^2+4*a*c) := by
    nlinarith only [ds,Real.sqrt_nonneg (b^2+4*a*c),hb,mul_pos ha hc]
  unfold root
  constructor
  · exact div_pos (sub_pos.mpr g) (by positivity)
  field_simp
  nlinarith only [ds]

private theorem sides {a b c x : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hx : 0<x) :
    (a*x^2+b*x-c≤0 ↔ x≤root a b c) ∧ (0≤a*x^2+b*x-c ↔ root a b c≤x) := by
  obtain ⟨h,r⟩ := root_ok ha hb hc
  have id : a*x^2+b*x-c = (x-root a b c)*(a*(x+root a b c)+b) := by linarith only [r]
  have hp : 0<a*(x+root a b c)+b := by positivity
  rw [id]
  constructor
  · exact ⟨fun q=>le_of_not_gt fun s=>not_lt.mpr q (mul_pos (sub_pos.mpr s) hp),
      fun q=>mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr q) hp.le⟩
  · exact ⟨fun q=>le_of_not_gt fun s=>not_lt.mpr q (mul_neg_of_neg_of_pos (sub_neg.mpr s) hp),
      fun q=>mul_nonneg (sub_nonneg.mpr q) hp.le⟩

private theorem bracket {a b c l r : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hl : 0<l) (hr : 0<r) (i : a*l^2+b*l-c<0) (j : 0<a*r^2+b*r-c) :
    l<root a b c ∧ root a b c<r :=
  ⟨lt_of_not_ge fun h=>not_le.mpr i ((sides ha hb hc hl).2.mpr h),
    lt_of_not_ge fun h=>not_le.mpr j ((sides ha hb hc hr).1.mpr h)⟩
def V0 : P := ⟨1016,1114,390⟩
def V1 : P := ⟨1015,1126,397⟩
def V2 : P := ⟨968,1242,475⟩
def V3 : P := ⟨944,1261,490⟩
def V4 : P := ⟨920,1280,498⟩
def V5 : P := ⟨896,1287,505⟩
def V6 : P := ⟨872,1303,503⟩
def r0 := root 7 12 1
def r1 := root 78 116 47
def r2 := root 15 19 24
def r3 := root 8 19 24
def r4 := root 7 7 24

theorem thresholds : 0<r0 ∧ r0<r1 ∧ r1<r2 ∧ r2<r3 ∧ r3<r4 ∧ r4<2 := by
  have h0 : 1/20<r0 ∧ r0<1/5 := by unfold r0;apply bracket <;> norm_num
  have h1 : 1/5<r1 ∧ r1<1/2 := by unfold r1;apply bracket <;> norm_num
  have h2 : 1/2<r2 ∧ r2<17/20 := by unfold r2;apply bracket <;> norm_num
  have h3 : 17/20<r3 ∧ r3<1 := by unfold r3;apply bracket <;> norm_num
  have h4 : 1<r4 ∧ r4<3/2 := by unfold r4;apply bracket <;> norm_num
  refine ⟨by linarith only [h0],h0.2.trans h1.1,h1.2.trans h2.1,h2.2.trans h3.1,
    h3.2.trans h4.1,by linarith only [h4]⟩

theorem compare0 {x : ℝ} (hx : 0<x) :
    (val V1 x ≤ val V0 x ↔ x≤r0) ∧ (val V0 x ≤ val V1 x ↔ r0≤x) := by
  have h := sides (a:=7) (b:=12) (c:=1) (by norm_num) (by norm_num) (by norm_num) hx
  unfold r0
  rw [←h.1,←h.2]
  norm_num [val,V0,V1]
  constructor <;> constructor <;> intro k <;> linarith only [k]

theorem compare1 {x : ℝ} (hx : 0<x) :
    (val V2 x ≤ val V1 x ↔ x≤r1) ∧ (val V1 x ≤ val V2 x ↔ r1≤x) := by
  have h := sides (a:=78) (b:=116) (c:=47) (by norm_num) (by norm_num) (by norm_num) hx
  unfold r1
  rw [←h.1,←h.2]
  norm_num [val,V1,V2]
  constructor <;> constructor <;> intro k <;> linarith only [k]

theorem compare2 {x : ℝ} (hx : 0<x) :
    (val V3 x ≤ val V2 x ↔ x≤r2) ∧ (val V2 x ≤ val V3 x ↔ r2≤x) := by
  have h := sides (a:=15) (b:=19) (c:=24) (by norm_num) (by norm_num) (by norm_num) hx
  unfold r2
  rw [←h.1,←h.2]
  norm_num [val,V2,V3]
  constructor <;> constructor <;> intro k <;> linarith only [k]

theorem compare3 {x : ℝ} (hx : 0<x) :
    (val V4 x ≤ val V3 x ↔ x≤r3) ∧ (val V3 x ≤ val V4 x ↔ r3≤x) := by
  have h := sides (a:=8) (b:=19) (c:=24) (by norm_num) (by norm_num) (by norm_num) hx
  unfold r3
  rw [←h.1,←h.2]
  norm_num [val,V3,V4]
  constructor <;> constructor <;> intro k <;> linarith only [k]

theorem compare4 {x : ℝ} (hx : 0<x) :
    (val V5 x ≤ val V4 x ↔ x≤r4) ∧ (val V4 x ≤ val V5 x ↔ r4≤x) := by
  have h := sides (a:=7) (b:=7) (c:=24) (by norm_num) (by norm_num) (by norm_num) hx
  unfold r4
  rw [←h.1,←h.2]
  norm_num [val,V4,V5]
  constructor <;> constructor <;> intro k <;> linarith only [k]

theorem compare5 (x : ℝ) :
    (val V6 x ≤ val V5 x ↔ x≤2 ∨ 6≤x) ∧ (val V5 x ≤ val V6 x ↔ 2≤x ∧ x≤6) := by
  have eq : val V5 x - val V6 x = 2*(x-2)*(x-6) := by norm_num [val,V5,V6];ring
  constructor
  · constructor
    · intro d;by_contra! h
      nlinarith only [eq,d,mul_neg_of_pos_of_neg (sub_pos.mpr h.1) (sub_neg.mpr h.2)]
    · rintro (d|d) <;> nlinarith only [eq,d,sq_nonneg (x-2),sq_nonneg (x-6)]
  · constructor
    · intro d;constructor <;> nlinarith only [eq,d,sq_nonneg (x-2),sq_nonneg (x-6)]
    · rintro ⟨d,f⟩
      nlinarith only [eq,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr d) (sub_nonpos.mpr f)]

#print axioms thresholds
end
end Packed
