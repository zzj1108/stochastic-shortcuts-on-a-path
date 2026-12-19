import BlocksGramMain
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
omit [Fintype V] [Nonempty V] in
theorem sum183 (G : Net V) (P : Finset V) (x : V) :
    (∑ y : ↥P, bit182 G x y) = ((G.N x ∩ P).card : ℚ) := by
  have a := dot182 G P x x
  rw [inter_self] at a
  rw [←a]
  apply sum_congr rfl
  intro i _
  unfold bit182
  split <;> norm_num

include h in
omit [Nonempty V] in
theorem transfer183 (C : Large G) :
    inc182 C * adj182 C + inc182 C = all182 _ _ := by
  ext i y
  rw [Matrix.add_apply,Matrix.mul_apply]
  change (∑ z : Ex182 C, bit182 G i z * bit182 G z y) + bit182 G i y = 1
  simp_rw [fun z : Ex182 C => sym182 G z y]
  have o := (mem_sdiff.mp y.property).2
  have k := h.unique i y (fun a => o (a ▸ i.property))
  rw [dot182,inter_eq_left.mpr (show G.N i.val ∩ G.N y.val ⊆ out181 C from
    fun _ a => mem_sdiff.mpr ⟨mem_univ _,C.ind.away i.property (mem_inter.mp a).1⟩),add_comm]
  unfold bit182
  unfold routes at k
  split_ifs at k ⊢ <;> exact_mod_cast k

include h in
omit [Nonempty V] in
theorem left183 (C : Large G) (α : Type) :
    inc182 C * all182 (Ex182 C) α = (57:ℚ) • all182 _ _ := by
  ext i j
  simp only [Matrix.mul_apply,inc182,all182,of_apply,mul_one,Matrix.smul_apply,smul_eq_mul]
  rw [sum183,inter_eq_left.mpr (show G.N i.val ⊆ out181 C from
    fun _ a => mem_sdiff.mpr ⟨mem_univ _,C.ind.away i.property a⟩),h.deg]
  norm_num

include h in
theorem right183 (C : Large G) (α : Type) :
    (inc182 C)ᵀ * all182 (Pt182 C) α = (8:ℚ) • all182 _ _ := by
  ext i j
  simp only [Matrix.mul_apply,inc182,all182,of_apply,mul_one,Matrix.smul_apply,smul_eq_mul,transpose_apply]
  simp_rw [fun x : Pt182 C => sym182 G x i]
  rw [sum183,h.coclique400 C.ind C.sz i (mem_sdiff.mp i.property).2]
  norm_num

include h in
theorem reg183 (C : Large G) (α : Type) :
    adj182 C * all182 (Ex182 C) α = (49:ℚ) • all182 _ _ := by
  ext i j
  simp only [Matrix.mul_apply,adj182,all182,of_apply,mul_one,Matrix.smul_apply,smul_eq_mul]
  have e : G.N i.val ∩ out181 C = ext181 C i := by ext; simp [out181,ext181]
  rw [sum183,e,size181 h (mem_sdiff.mp i.property).2]
  norm_num
#print axioms transfer183
#print axioms reg183
#print axioms right183

end Shortcuts.Horizon.Trade
