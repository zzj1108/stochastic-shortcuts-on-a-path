import CubicLawMain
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
include h in
theorem reg186 (C : Large G) (α : Type) :
    all182 α (Ex182 C) * adj182 C = (49:ℚ) • all182 _ _ := by
  have r := congrArg Matrix.transpose (reg183 h C α)
  rw [transpose_mul,trans182,transpose_smul] at r
  exact r

include h in
theorem midStep186 (C : Large G) :
    mid185 C * adj182 C = (48:ℚ) • adj182 C + (40:ℚ) • mid185 C + (42:ℚ) • far185 C := by
  have a := reg186 h C (Ex182 C)
  rw [←partition185 h C,Matrix.add_mul,Matrix.add_mul,Matrix.add_mul,Matrix.one_mul,farStep185 h] at a
  have e : adj182 C * adj182 C = mid185 C + (49:ℚ) • (1 : Matrix (Ex182 C) (Ex182 C) ℚ) :=
    (sub_add_cancel _ _).symm
  rw [e] at a
  ext i j
  have k := congrArg (fun T : Matrix (Ex182 C) (Ex182 C) ℚ => T i j) a
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at *
  linarith

include h in
theorem cubic186 (C : Large G) :
    adj182 C * adj182 C * adj182 C =
    (97:ℚ) • adj182 C + (40:ℚ) • mid185 C + (42:ℚ) • far185 C := by
  have a := midStep186 h C
  unfold mid185 at a ⊢
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul] at a
  ext i j
  have k := congrArg (fun T : Matrix (Ex182 C) (Ex182 C) ℚ => T i j) a
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at *
  linarith
#print axioms midStep186
#print axioms cubic186

end Shortcuts.Horizon.Trade
