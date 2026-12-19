import FootprintMain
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
def pool143 (C : Large G) (x : V) (P : Finset V) :=
  univ.filter fun z => z ∉ C.pts ∧ z ∉ G.N x ∧ shadow142 C x z = P

variable {P : Finset V}
include h in
omit [Nonempty V] in
theorem at143 (m : z ∈ pool143 C x P) (p : y ∈ P) :
    ∃! u, u ∈ cls103 C x y ∧ u ∈ G.N z := by
  obtain ⟨_,_,o,e⟩ := mem_filter.mp m
  rw [←e] at p
  obtain ⟨l,u,q⟩ := mem_filter.mp p
  exact ⟨u,q,fun _ i => h.only (show y ≠ z from fun a => o (a ▸ l))
    (data103 i.1).2.1 i.2 (data103 q.1).2.1 q.2⟩

include h s in
theorem weave143 (p : y ∈ G.N x) (r : mult97 L y = 7)
    (m : j ∈ absent141 x y L) (n : y ≠ j)
    (a : u ∈ cls103 C x y) (c : v ∈ cls103 C x j) :
    ∃! z, z ∈ pool143 C x (absent141 x y L) ∧ z ∈ G.N u ∧ z ∈ G.N v := by
  have q := (mem_sdiff.mp m).1
  obtain ⟨au,ay,ac⟩ := data103 a
  obtain ⟨cv,cj,cc⟩ := data103 c
  have ne : u ≠ v := by
    intro e
    subst v
    exact n (h.only au.symm p (G.sym ay) q (G.sym cj))
  obtain ⟨z,g,k⟩ := h.via ne (fun e => C.ind.away ac e cc)
  have o : z ∉ G.N x := fun e => n ((h.only au.symm p (G.sym ay) e g).trans
    (h.only cv.symm e k q (G.sym cj)))
  have free (B : Large G) (b : B ∈ L) (l : z ∈ B.pts) : False :=
    apart141 m n.symm b ((del103 h s b p a).mp (B.ind.away l (G.sym g)))
      ((del103 h s b q c).mp (B.ind.away l (G.sym k)))
  have zc := C.ind.away ac g
  have eq := locate142 h s zc o (mem_filter.mpr ⟨p,u,a,G.sym g⟩) r free
  exact ⟨z,⟨mem_filter.mpr ⟨mem_univ _,zc,o,eq⟩,g,k⟩,fun _ t => h.only ne t.2.1 t.2.2 g k⟩

include h s in
theorem poolSize143 (p : y ∈ G.N x) (r : mult97 L y = 7) :
    (pool143 C x (absent141 x y L)).card = 49 := by
  let P := absent141 x y L
  have sz : P.card = 8 := by have := vacancy141 h s p; unfold P; omega
  obtain ⟨j,m,n⟩ := exists_mem_ne (show 1 < P.card by omega) y
  let D := cls103 C x y ×ˢ cls103 C x j
  have get (i : V × V) (l : i ∈ D) :
      ∃ z, z ∈ pool143 C x P ∧ z ∈ G.N i.1 ∧ z ∈ G.N i.2 :=
    (weave143 h s p r m n.symm (mem_product.mp l).1 (mem_product.mp l).2).exists
  choose! f b a c using get
  have inj : Set.InjOn f ↑D := by
    intro i l k u eq
    apply Prod.ext
    · exact (at143 h (b i l) (miss141 p)).unique ⟨(mem_product.mp l).1,G.sym (a i l)⟩
        ⟨(mem_product.mp u).1,G.sym (eq.symm ▸ a k u)⟩
    exact (at143 h (b i l) m).unique ⟨(mem_product.mp l).2,G.sym (c i l)⟩
      ⟨(mem_product.mp u).2,G.sym (eq.symm ▸ c k u)⟩
  have eq : D.image f = pool143 C x P := by
    apply Subset.antisymm (image_subset_iff.mpr b)
    intro z u
    obtain ⟨i,⟨iy,iz⟩,_⟩ := at143 h u (miss141 p)
    obtain ⟨k,⟨kj,kz⟩,_⟩ := at143 h u m
    have l : (i,k) ∈ D := mem_product.mpr ⟨iy,kj⟩
    exact mem_image.mpr ⟨_,l,(weave143 h s p r m n.symm iy kj).unique
      ⟨b _ l,a _ l,c _ l⟩ ⟨u,G.sym iz,G.sym kz⟩⟩
  change (pool143 C x P).card = 49
  rw [←eq,card_image_of_injOn inj]
  unfold D
  rw [card_product,size103 h s p,size103 h s (mem_sdiff.mp m).1]
#print axioms at143
#print axioms weave143
#print axioms poolSize143

end Shortcuts.Horizon.Trade
