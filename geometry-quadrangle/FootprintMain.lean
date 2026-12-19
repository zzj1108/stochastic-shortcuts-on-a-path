import VacancyMain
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
def shadow142 (C : Large G) (x z : V) :=
  (G.N x).filter fun p => ∃ u ∈ cls103 C x p, u ∈ G.N z

include h s in
theorem shadowSize142 (a : z ∉ C.pts) (o : z ∉ G.N x) :
    (shadow142 C x z).card = 8 := by
  let D := G.N z ∩ C.pts
  have get (i : V) (m : i ∈ D) : ∃ p ∈ G.N x, i ∈ cls103 C x p := by
    obtain ⟨i1,i2⟩ := mem_inter.mp m
    exact (class103 h s i2 (fun e => o (e ▸ G.sym i1))).exists
  choose! f r k using get
  have inj : Set.InjOn f ↑D := by
    intro i m j l eq
    have n : f i ≠ z := fun e => o (e ▸ r i m)
    exact h.only n (data103 (k i m)).2.1 (mem_inter.mp m).1
      (eq.symm ▸ (data103 (k j l)).2.1) (mem_inter.mp l).1
  have eq : D.image f = shadow142 C x z := by
    apply Subset.antisymm
    · exact image_subset_iff.mpr fun i m => mem_filter.mpr ⟨r i m,i,k i m,(mem_inter.mp m).1⟩
    intro p m
    obtain ⟨pp,i,ip,iz⟩ := mem_filter.mp m
    have d := data103 ip
    have u : i ∈ D := mem_inter.mpr ⟨iz,d.2.2⟩
    exact mem_image.mpr ⟨i,u,(class103 h s d.2.2 d.1).unique ⟨r i u,k i u⟩ ⟨pp,ip⟩⟩
  rw [←eq,card_image_of_injOn inj]
  exact h.coclique400 C.ind C.sz z a

include h s in
theorem capture142 (b : B ∈ L) (m : y ∈ shadow142 C x z)
    (n : p ∈ shadow142 C x z) (ne : y ≠ p) (by' : y ∈ B.pts) (bp : p ∈ B.pts) :
    z ∈ B.pts := by
  obtain ⟨yp,u,uy,uz⟩ := mem_filter.mp m
  obtain ⟨pp,v,vp,vz⟩ := mem_filter.mp n
  obtain ⟨l,k,r⟩ := data103 uy
  obtain ⟨j,g,w⟩ := data103 vp
  have diff : u ≠ v := fun e => ne (h.only l.symm yp (G.sym k) pp (e.symm ▸ G.sym g))
  exact (mem_sdiff.mp (forced81 h ((sym B C).trans (s.tight B b))
    (mem_sdiff.mpr ⟨r,(del103 h s b yp uy).mpr by'⟩)
    (mem_sdiff.mpr ⟨w,(del103 h s b pp vp).mpr bp⟩) diff (G.sym uz) (G.sym vz))).1

include h s in
theorem locate142 (a : z ∉ C.pts) (o : z ∉ G.N x) (m : y ∈ shadow142 C x z)
    (r : mult97 L y = 7) (free : ∀ B ∈ L, z ∉ B.pts) :
    shadow142 C x z = absent141 x y L := by
  apply eq_of_subset_of_card_le
  · intro p l
    refine mem_sdiff.mpr ⟨(mem_filter.mp l).1,?_⟩
    intro u
    obtain ⟨B,b,k⟩ := mem_biUnion.mp u
    obtain ⟨bb,by'⟩ := mem_filter.mp b
    exact free B bb (capture142 h s bb l m (mem_erase.mp k).1
      (mem_inter.mp (mem_erase.mp k).2).2 by')
  have := vacancy141 h s (mem_filter.mp m).1
  rw [shadowSize142 h s a o]
  omega
#print axioms shadowSize142
#print axioms capture142
#print axioms locate142

end Shortcuts.Horizon.Trade
