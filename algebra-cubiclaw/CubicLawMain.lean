import CollisionMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
open scoped Classical
variable {L : Finset (Large G)} {i j k u v w : V}
variable (h : Moore G 57) (s : Family97 C x L) (t : L.card = 57)
variable (b : B ∈ L) (g : Arm107 C x B A)
variable {H J K M : Large G} {p q r a c : V}
local notation "μ" => mate128 C x L
open Matrix
def far185 (C : Large G) := gram184 C - (8:ℚ) • (1 : Matrix (Ex182 C) (Ex182 C) ℚ)
def mid185 (C : Large G) := adj182 C * adj182 C - (49:ℚ) • (1 : Matrix (Ex182 C) (Ex182 C) ℚ)
include h in
omit [Nonempty V] in
theorem partition185 (C : Large G) :
    1 + adj182 C + mid185 C + far185 C = all182 _ _ := by
  have k := collision184 h C
  unfold mid185 far185
  ext i j
  have u := congrArg (fun T : Matrix (Ex182 C) (Ex182 C) ℚ => T i j) k
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at *
  linarith
include h in
theorem transport185 (C : Large G) :
    gram184 C * adj182 C = (8:ℚ) • all182 _ _ - gram184 C := by
  have a := eq_sub_of_add_eq (transfer183 h C)
  rw [gram184,Matrix.mul_assoc,a,Matrix.mul_sub,right183 h]
include h in
theorem farStep185 (C : Large G) :
    far185 C * adj182 C = (8:ℚ) • mid185 C + (7:ℚ) • far185 C := by
  have k := partition185 h C
  rw [far185,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,transport185 h,←k]
  unfold far185
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring
#print axioms partition185
#print axioms transport185
#print axioms farStep185

end Shortcuts.Horizon.Trade
