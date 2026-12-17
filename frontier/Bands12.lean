import Moves
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace LimitPath
noncomputable section
variable {e f g j : Edge} {r d x : ℝ}
theorem diff_cut (e f g j : Edge) (x : ℝ) : diffRow e f g j x=
    iv 0 A (diffSave e f g j x)+iv A (1/2) (diffSave e f g j x)+iv (1/2) B (diffSave e f g j x)+iv B 1 (diffSave e f g j x) := by
  change iv 0 1 (diffSave e f g j x)=_
  have c := diff_cont e f g j x
  rw [iv_add c 0 B,iv_add c 0 (1/2),iv_add c 0 A]
theorem stripL (w : Slide e f g j r d) (hx : L r x) :
    |diffRow e f g j x-(leftC e f-leftC g j)| ≤ 80*r*d := by
  have h := basic
  have t := w.w.rn
  have k:=hx
  unfold L at k
  obtain ⟨hl,hm,ha,hb⟩ := w.constants
  have hz : |(0:ℝ)|≤4*d := by rw [abs_zero];linarith [w.nn]
  have q := diff_cont e f g j x
  have z0 := slice_slide q (by linarith : 0≤A) t w.nn (w.bound x) hz (by
    intro y dy gy
    have hy : L r y := by unfold L;linarith
    unfold diffSave
    simp only [zoneLL w.w hx hy, zoneLL w.v hx hy,sub_self])
  have z1 := slice_slide q (by linarith : A≤(1/2)) t w.nn (w.bound x) ha (by
    intro y dy gy
    have hy : I r y := by unfold I;constructor <;> linarith
    unfold diffSave
    simp only [zoneLI w.w hx hy, zoneLI w.v hx hy,sub_self])
  have z2 := slice_slide q (by linarith : (1/2)≤B) t w.nn (w.bound x) hm (by
    intro y dy gy
    have hy : J r y := by unfold J;constructor <;> linarith
    unfold diffSave
    simp only [zoneLJ w.w hx hy, zoneLJ w.v hx hy,sub_self])
  have z3 := slice_slide q (by linarith : B≤1) t w.nn (w.bound x) hl (by
    intro y dy gy
    have hy : P r y := by unfold P;linarith
    unfold diffSave
    simp only [zoneLP w.w hx hy, zoneLP w.v hx hy,sub_self])
  rw [diff_cut]
  unfold leftC
  simp only [abs_le,AB.1,AB.2] at z0 z1 z2 z3 ⊢
  constructor <;> linarith only [z0,z1,z2,z3,mul_nonneg t w.nn]

theorem stripI (w : Slide e f g j r d) (hx : I r x) :
    |diffRow e f g j x-(-(lenG e f-lenG g j)*x+(upC e f-upC g j))| ≤ 80*r*d := by
  have h := basic
  have t := w.w.rn
  have k:=hx
  unfold I at k
  obtain ⟨hl,hm,ha,hb⟩ := w.constants
  have hz : |(0:ℝ)|≤4*d := by rw [abs_zero];linarith [w.nn]
  have q := diff_cont e f g j x
  have z0 := slice_slide q (by linarith : 0≤A) t w.nn (w.bound x) ha (by
    intro y dy gy
    have hy : L r y := by unfold L;linarith
    rw [diff_sym]
    unfold diffSave
    simp only [zoneLI w.w hy hx, zoneLI w.v hy hx,sub_self])
  have z1 := slice_slide q (by linarith : A≤(1/2)) t w.nn (w.bound x) hz (by
    intro y dy gy
    have hy : I r y := by unfold I;constructor <;> linarith
    unfold diffSave
    simp only [zoneII w.w hx hy, zoneII w.v hx hy,sub_self])
  have z2 := slice_slide q (by linarith : (1/2)≤(x+H)) t w.nn (w.bound x) hz (by
    intro y dy gy
    have hy : J r y := by unfold J;constructor <;> linarith
    unfold diffSave
    simp only [zoneIJnear w.w hx hy (by linarith), zoneIJnear w.v hx hy (by linarith),sub_self])
  have z3 := slice_slide q (by linarith : (x+H)≤B) t w.nn (w.bound x) hl (by
    intro y dy gy
    have hy : J r y := by unfold J;constructor <;> linarith
    unfold diffSave
    simp only [zoneIJfar w.w hx hy (by linarith), zoneIJfar w.v hx hy (by linarith),sub_self])
  have z4 := slice_slide q (by linarith : B≤1) t w.nn (w.bound x) hm (by
    intro y dy gy
    have hy : P r y := by unfold P;linarith
    unfold diffSave
    simp only [zoneIP w.w hx hy, zoneIP w.v hx hy,sub_self])
  rw [diff_cut,iv_add q (1/2) (x+H) B]
  unfold upC
  simp only [abs_le,AB.1,AB.2] at z0 z1 z2 z3 z4 ⊢
  constructor <;> linarith only [z0,z1,z2,z3,z4,mul_nonneg t w.nn]

theorem stripJ (w : Slide e f g j r d) (hx : J r x) :
    |diffRow e f g j x-((lenG e f-lenG g j)*x+(downC e f-downC g j))| ≤ 80*r*d := by
  have h := basic
  have t := w.w.rn
  have k:=hx
  unfold J at k
  obtain ⟨hl,hm,ha,hb⟩ := w.constants
  have hz : |(0:ℝ)|≤4*d := by rw [abs_zero];linarith [w.nn]
  have q := diff_cont e f g j x
  have z0 := slice_slide q (by linarith : 0≤A) t w.nn (w.bound x) hm (by
    intro y dy gy
    have hy : L r y := by unfold L;linarith
    rw [diff_sym]
    unfold diffSave
    simp only [zoneLJ w.w hy hx, zoneLJ w.v hy hx,sub_self])
  have z1 := slice_slide q (by linarith : A≤(x-H)) t w.nn (w.bound x) hl (by
    intro y dy gy
    have hy : I r y := by unfold I;constructor <;> linarith
    rw [diff_sym]
    unfold diffSave
    simp only [zoneIJfar w.w hy hx (by linarith), zoneIJfar w.v hy hx (by linarith),sub_self])
  have z2 := slice_slide q (by linarith : (x-H)≤(1/2)) t w.nn (w.bound x) hz (by
    intro y dy gy
    have hy : I r y := by unfold I;constructor <;> linarith
    rw [diff_sym]
    unfold diffSave
    simp only [zoneIJnear w.w hy hx (by linarith), zoneIJnear w.v hy hx (by linarith),sub_self])
  have z3 := slice_slide q (by linarith : (1/2)≤B) t w.nn (w.bound x) hz (by
    intro y dy gy
    have hy : J r y := by unfold J;constructor <;> linarith
    unfold diffSave
    simp only [zoneJJ w.w hx hy, zoneJJ w.v hx hy,sub_self])
  have z4 := slice_slide q (by linarith : B≤1) t w.nn (w.bound x) hb (by
    intro y dy gy
    have hy : P r y := by unfold P;linarith
    unfold diffSave
    simp only [zoneJP w.w hx hy, zoneJP w.v hx hy,sub_self])
  rw [diff_cut,iv_add q A (x-H) (1/2)]
  unfold downC
  simp only [abs_le,AB.1,AB.2] at z0 z1 z2 z3 z4 ⊢
  constructor <;> linarith only [z0,z1,z2,z3,z4,mul_nonneg t w.nn]

theorem stripP (w : Slide e f g j r d) (hx : P r x) :
    |diffRow e f g j x-(rightC e f-rightC g j)| ≤ 80*r*d := by
  have h := basic
  have t := w.w.rn
  have k:=hx
  unfold P at k
  obtain ⟨hl,hm,ha,hb⟩ := w.constants
  have hz : |(0:ℝ)|≤4*d := by rw [abs_zero];linarith [w.nn]
  have q := diff_cont e f g j x
  have z0 := slice_slide q (by linarith : 0≤A) t w.nn (w.bound x) hl (by
    intro y dy gy
    have hy : L r y := by unfold L;linarith
    rw [diff_sym]
    unfold diffSave
    simp only [zoneLP w.w hy hx, zoneLP w.v hy hx,sub_self])
  have z1 := slice_slide q (by linarith : A≤(1/2)) t w.nn (w.bound x) hm (by
    intro y dy gy
    have hy : I r y := by unfold I;constructor <;> linarith
    rw [diff_sym]
    unfold diffSave
    simp only [zoneIP w.w hy hx, zoneIP w.v hy hx,sub_self])
  have z2 := slice_slide q (by linarith : (1/2)≤B) t w.nn (w.bound x) hb (by
    intro y dy gy
    have hy : J r y := by unfold J;constructor <;> linarith
    rw [diff_sym]
    unfold diffSave
    simp only [zoneJP w.w hy hx, zoneJP w.v hy hx,sub_self])
  have z3 := slice_slide q (by linarith : B≤1) t w.nn (w.bound x) hz (by
    intro y dy gy
    have hy : P r y := by unfold P;linarith
    unfold diffSave
    simp only [zonePP w.w hx hy, zonePP w.v hx hy,sub_self])
  rw [diff_cut]
  unfold rightC
  simp only [abs_le,AB.1,AB.2] at z0 z1 z2 z3 ⊢
  constructor <;> linarith only [z0,z1,z2,z3,mul_nonneg t w.nn]
end
end LimitPath
