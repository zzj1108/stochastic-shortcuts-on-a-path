import TransferMapMain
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
def gram184 (C : Large G) := (inc182 C)ᵀ * inc182 C
omit [Nonempty V] in
theorem entry184 (C : Large G) (i j : Ex182 C) :
    gram184 C i j = ((G.N i.val ∩ G.N j.val ∩ C.pts).card : ℚ) := by
  simp only [gram184,Matrix.mul_apply,transpose_apply,inc182,of_apply]
  simp_rw [fun x : Pt182 C => sym182 G x i,fun x : Pt182 C => sym182 G x j]
  exact dot182 G C.pts _ _

omit [Nonempty V] in
theorem square184 (C : Large G) (i j : Ex182 C) :
    (adj182 C * adj182 C) i j = ((G.N i.val ∩ G.N j.val ∩ out181 C).card : ℚ) := by
  simp only [Matrix.mul_apply,adj182,of_apply]
  simp_rw [fun x : Ex182 C => sym182 G x j]
  exact dot182 G (out181 C) _ _

include h in
omit [Nonempty V] in
theorem collision184 (C : Large G) :
    adj182 C * adj182 C + adj182 C + gram184 C =
      (56:ℚ) • (1 : Matrix (Ex182 C) (Ex182 C) ℚ) + all182 _ _ := by
  ext i j
  rw [Matrix.add_apply,Matrix.add_apply,square184,entry184,add_right_comm]
  have a := card_sdiff_add_card_inter (G.N i.val ∩ G.N j.val) C.pts
  have e : G.N i.val ∩ G.N j.val ∩ out181 C = (G.N i.val ∩ G.N j.val) \ C.pts := by
    ext; simp [out181,and_assoc]
  rw [e,←Nat.cast_add,a,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases n : i = j
  · subst j
    norm_num [adj182,bit182,G.loop,h.deg,all182]
  have k := h.unique i j (fun t => n (Subtype.ext t))
  rw [if_neg n,mul_zero,zero_add,add_comm]
  change bit182 G i j + _ = 1
  unfold bit182
  unfold routes at k
  split_ifs at k ⊢ <;> exact_mod_cast k
#print axioms entry184
#print axioms square184
#print axioms collision184

end Shortcuts.Horizon.Trade
