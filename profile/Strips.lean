import Controls
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace LimitPath
noncomputable section
variable {e f : Edge} {r x : ℝ}
def leftC (e f : Edge) := H*(leftG e f+midG e f)+A*lenG e f
def rightC (e f : Edge) := H*(rightG e f+midG e f)+A*lenG e f
def upC (e f : Edge) := A*(leftG e f+midG e f)+1/2*lenG e f
def downC (e f : Edge) := A*(rightG e f+midG e f)-1/2*lenG e f

theorem row_cut (e f : Edge) (x : ℝ) : row e f x=
    iv 0 A (save e f x)+iv A (1/2) (save e f x)+iv (1/2) B (save e f x)+iv B 1 (save e f x) := by
  change iv 0 1 (save e f x)=_
  have c := save_cont e f x
  rw [iv_add c 0 B,iv_add c 0 (1/2),iv_add c 0 A]
theorem AB : A=1/2-H ∧ B=1/2+H := by
  have h:=basic;constructor <;>linarith

theorem rowL (w : Window e f r) (hx : L r x) :
    |row e f x-leftC e f| ≤ 60*r^2 := by
  have h := basic
  have t := w.rn
  have k:=hx
  unfold L at k
  obtain ⟨_,_,hl,hm,ha,hb⟩ := w.basic_bounds
  have hz : |(0:ℝ)|≤2*r := by rw [abs_zero];linarith
  have q := save_cont e f x
  have z0 := slice_err q (by linarith : 0≤A) t (w.control x) hz (by
    intro y d g
    have hy : L r y := by unfold L;linarith
    exact zoneLL w hx hy)
  have z1 := slice_err q (by linarith : A≤(1/2)) t (w.control x) ha (by
    intro y d g
    have hy : I r y := by unfold I;constructor <;> linarith
    exact zoneLI w hx hy)
  have z2 := slice_err q (by linarith : (1/2)≤B) t (w.control x) hm (by
    intro y d g
    have hy : J r y := by unfold J;constructor <;> linarith
    exact zoneLJ w hx hy)
  have z3 := slice_err q (by linarith : B≤1) t (w.control x) hl (by
    intro y d g
    have hy : P r y := by unfold P;linarith
    exact zoneLP w hx hy)
  rw [row_cut]
  unfold leftC
  simp only [abs_le,AB.1,AB.2] at z0 z1 z2 z3 ⊢
  constructor <;> linarith only [z0,z1,z2,z3,sq_nonneg r]

theorem rowI (w : Window e f r) (hx : I r x) :
    |row e f x-(-lenG e f*x+upC e f)| ≤ 60*r^2 := by
  have h := basic
  have t := w.rn
  have k:=hx
  unfold I at k
  obtain ⟨_,_,hl,hm,ha,hb⟩ := w.basic_bounds
  have hz : |(0:ℝ)|≤2*r := by rw [abs_zero];linarith
  have q := save_cont e f x
  have z0 := slice_err q (by linarith : 0≤A) t (w.control x) ha (by
    intro y d g
    have hy : L r y := by unfold L;linarith
    rw [sym_save]
    exact zoneLI w hy hx)
  have z1 := slice_err q (by linarith : A≤(1/2)) t (w.control x) hz (by
    intro y d g
    have hy : I r y := by unfold I;constructor <;> linarith
    exact zoneII w hx hy)
  have z2 := slice_err q (by linarith : (1/2)≤(x+H)) t (w.control x) hz (by
    intro y d g
    have hy : J r y := by unfold J;constructor <;> linarith
    exact zoneIJnear w hx hy (by linarith))
  have z3 := slice_err q (by linarith : (x+H)≤B) t (w.control x) hl (by
    intro y d g
    have hy : J r y := by unfold J;constructor <;> linarith
    exact zoneIJfar w hx hy (by linarith))
  have z4 := slice_err q (by linarith : B≤1) t (w.control x) hm (by
    intro y d g
    have hy : P r y := by unfold P;linarith
    exact zoneIP w hx hy)
  rw [row_cut,iv_add q (1/2) (x+H) B]
  unfold upC
  simp only [abs_le,AB.1,AB.2] at z0 z1 z2 z3 z4 ⊢
  constructor <;> linarith only [z0,z1,z2,z3,z4,sq_nonneg r]

theorem rowJ (w : Window e f r) (hx : J r x) :
    |row e f x-(lenG e f*x+downC e f)| ≤ 60*r^2 := by
  have h := basic
  have t := w.rn
  have k:=hx
  unfold J at k
  obtain ⟨_,_,hl,hm,ha,hb⟩ := w.basic_bounds
  have hz : |(0:ℝ)|≤2*r := by rw [abs_zero];linarith
  have q := save_cont e f x
  have z0 := slice_err q (by linarith : 0≤A) t (w.control x) hm (by
    intro y d g
    have hy : L r y := by unfold L;linarith
    rw [sym_save]
    exact zoneLJ w hy hx)
  have z1 := slice_err q (by linarith : A≤(x-H)) t (w.control x) hl (by
    intro y d g
    have hy : I r y := by unfold I;constructor <;> linarith
    rw [sym_save]
    exact zoneIJfar w hy hx (by linarith))
  have z2 := slice_err q (by linarith : (x-H)≤(1/2)) t (w.control x) hz (by
    intro y d g
    have hy : I r y := by unfold I;constructor <;> linarith
    rw [sym_save]
    exact zoneIJnear w hy hx (by linarith))
  have z3 := slice_err q (by linarith : (1/2)≤B) t (w.control x) hz (by
    intro y d g
    have hy : J r y := by unfold J;constructor <;> linarith
    exact zoneJJ w hx hy)
  have z4 := slice_err q (by linarith : B≤1) t (w.control x) hb (by
    intro y d g
    have hy : P r y := by unfold P;linarith
    exact zoneJP w hx hy)
  rw [row_cut,iv_add q A (x-H) (1/2)]
  unfold downC
  simp only [abs_le,AB.1,AB.2] at z0 z1 z2 z3 z4 ⊢
  constructor <;> linarith only [z0,z1,z2,z3,z4,sq_nonneg r]

theorem rowP (w : Window e f r) (hx : P r x) :
    |row e f x-rightC e f| ≤ 60*r^2 := by
  have h := basic
  have t := w.rn
  have k:=hx
  unfold P at k
  obtain ⟨_,_,hl,hm,ha,hb⟩ := w.basic_bounds
  have hz : |(0:ℝ)|≤2*r := by rw [abs_zero];linarith
  have q := save_cont e f x
  have z0 := slice_err q (by linarith : 0≤A) t (w.control x) hl (by
    intro y d g
    have hy : L r y := by unfold L;linarith
    rw [sym_save]
    exact zoneLP w hy hx)
  have z1 := slice_err q (by linarith : A≤(1/2)) t (w.control x) hm (by
    intro y d g
    have hy : I r y := by unfold I;constructor <;> linarith
    rw [sym_save]
    exact zoneIP w hy hx)
  have z2 := slice_err q (by linarith : (1/2)≤B) t (w.control x) hb (by
    intro y d g
    have hy : J r y := by unfold J;constructor <;> linarith
    rw [sym_save]
    exact zoneJP w hy hx)
  have z3 := slice_err q (by linarith : B≤1) t (w.control x) hz (by
    intro y d g
    have hy : P r y := by unfold P;linarith
    exact zonePP w hx hy)
  rw [row_cut]
  unfold rightC
  simp only [abs_le,AB.1,AB.2] at z0 z1 z2 z3 ⊢
  constructor <;> linarith only [z0,z1,z2,z3,sq_nonneg r]
end
end LimitPath
