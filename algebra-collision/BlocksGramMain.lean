import ShellMain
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
abbrev Pt182 (C : Large G) := ↥C.pts
abbrev Ex182 (C : Large G) := ↥(out181 C)
def all182 (α β : Type) : Matrix α β ℚ := Matrix.of fun _ _ => 1
def bit182 (G : Net V) (i j : V) : ℚ := if j ∈ G.N i then 1 else 0
def inc182 (C : Large G) : Matrix (Pt182 C) (Ex182 C) ℚ :=
  Matrix.of fun x y => bit182 G x y
def adj182 (C : Large G) : Matrix (Ex182 C) (Ex182 C) ℚ :=
  Matrix.of fun x y => bit182 G x y
omit [Fintype V] [Nonempty V] in
theorem sym182 (G : Net V) (i j : V) : bit182 G i j = bit182 G j i := by
  have e : j ∈ G.N i ↔ i ∈ G.N j := ⟨fun a => G.sym a,fun a => G.sym a⟩
  simp [bit182,e]
omit [Nonempty V] in
theorem trans182 (C : Large G) : (adj182 C)ᵀ = adj182 C := by
  ext i j
  exact sym182 G _ _
omit [Fintype V] [Nonempty V] in
theorem dot182 (G : Net V) (P : Finset V) (i j : V) :
    (∑ z : ↥P, bit182 G i z * bit182 G j z) = ((G.N i ∩ G.N j ∩ P).card : ℚ) := by
  rw [← sum_subtype P (fun _ => Iff.rfl) (fun z => bit182 G i z * bit182 G j z)]
  simp only [bit182,ite_mul,one_mul,zero_mul]
  have eq (z : V) : (if z ∈ G.N i then (if z ∈ G.N j then (1 : ℚ) else 0) else 0) =
      if z ∈ G.N i ∧ z ∈ G.N j then 1 else 0 := by split_ifs <;> tauto
  simp_rw [eq]
  rw [sum_boole]
  congr 2
  ext; simp only [mem_filter,mem_inter];tauto

include h in
omit [Nonempty V] in
theorem gram182 (C : Large G) :
    inc182 C * (inc182 C)ᵀ = (56:ℚ) • (1 : Matrix (Pt182 C) (Pt182 C) ℚ) + all182 _ _ := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ z : Ex182 C, bit182 G i z * bit182 G j z) = _
  rw [dot182,inter_eq_left.mpr (show G.N i.val ∩ G.N j.val ⊆ out181 C from
    fun _ a => mem_sdiff.mpr ⟨mem_univ _,C.ind.away i.property (mem_inter.mp a).1⟩)]
  by_cases e : i = j
  · subst j
    simp [h.deg,all182]
    norm_num
  have k := h.unique i j (fun a => e (Subtype.ext a))
  rw [routes,if_neg (fun a => C.ind.away i.property a j.property),zero_add] at k
  simp [k,all182,Matrix.one_apply,e]
#print axioms trans182
#print axioms dot182
#print axioms gram182

end Shortcuts.Horizon.Trade
