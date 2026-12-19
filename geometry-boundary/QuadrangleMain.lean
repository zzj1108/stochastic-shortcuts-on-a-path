import CrossingMain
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
variable {P : Finset V}
include h in
theorem pencil163 (p : Flat162 C P) (x : V) (m : x ∈ P) :
      ((G.N x).filter fun y => y ∈ labels162 C P).card = 8 := by
    let S := (G.N x).filter fun y => y ∈ labels162 C P
    have part (y : V) (a : y ∈ S) : ((P.erase x).filter fun u => u ∈ G.N y).card = 7 := by
      obtain ⟨b,j⟩ := mem_filter.mp a
      obtain ⟨_,o,sub⟩ := mem_filter.mp j
      have e : (P.erase x).filter (fun u => u ∈ G.N y) = (line161 C y).erase x := by
        ext u
        simp only [mem_filter,mem_erase,line161,mem_inter]
        have i := @p.1 u
        have k : u ∈ G.N y ∧ u ∈ C.pts → u ∈ P := fun g => sub (mem_inter.mpr g)
        tauto
      rw [e,card_erase_of_mem (show x ∈ line161 C y from mem_inter.mpr ⟨G.sym b,p.1 m⟩),
        line161,h.coclique400 C.ind C.sz y o]
    have one (u : V) (a : u ∈ P.erase x) : (S.filter fun y => u ∈ G.N y).card = 1 := by
      obtain ⟨n,k⟩ := mem_erase.mp a
      obtain ⟨y,i,j⟩ := h.via n (fun e => C.ind.away (p.1 k) e (p.1 m))
      have o := C.ind.away (p.1 m) j
      have sub := p.2.2 y o (one_lt_card.mpr ⟨u,mem_inter.mpr ⟨mem_inter.mpr ⟨G.sym i,p.1 k⟩,k⟩,
        x,mem_inter.mpr ⟨mem_inter.mpr ⟨G.sym j,p.1 m⟩,m⟩,n⟩)
      apply card_eq_one.mpr
      refine ⟨y,eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
        ⟨j,mem_filter.mpr ⟨mem_univ _,o,sub⟩⟩,G.sym i⟩,?_⟩⟩
      intro z l
      exact h.only n (G.sym (mem_filter.mp l).2) (mem_filter.mp (mem_filter.mp l).1).1 i j
    have u := degreeSum131 S (P.erase x) (fun y i => i ∈ G.N y)
    rw [sum_congr rfl part,sum_congr rfl one,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
      card_erase_of_mem m,p.2.1] at u
    change S.card = 8
    omega
include h in
theorem meet163 (p : Flat162 C P) (a : y ∈ labels162 C P) (b : z ∈ labels162 C P) :
    meet161 C y z := by
  obtain ⟨_,o,l⟩ := mem_filter.mp a
  obtain ⟨_,q,k⟩ := mem_filter.mp b
  have sz : (line161 C y).card = 8 := h.coclique400 C.ind C.sz y o
  obtain ⟨x,m⟩ := card_pos.mp (show 0 < (line161 C y).card by omega)
  by_cases e : x ∈ G.N z
  · exact ⟨x,(mem_inter.mp m).2,G.sym (mem_inter.mp m).1,G.sym e⟩
  let R := (G.N x).filter fun i => i ∈ labels162 C P
  have ex (u : V) (g : u ∈ line161 C z) : ∃ i ∈ R, i ∈ G.N u := by
    have n : x ≠ u := fun t => e (t.symm ▸ (mem_inter.mp g).1)
    obtain ⟨i,r,s⟩ := h.via n (fun j => C.ind.away (p.1 (l m)) j (p.1 (k g)))
    have d := C.ind.away (p.1 (l m)) r
    have sub := p.2.2 i d (one_lt_card.mpr ⟨x,mem_inter.mpr
      ⟨mem_inter.mpr ⟨G.sym r,p.1 (l m)⟩,l m⟩,u,mem_inter.mpr
      ⟨mem_inter.mpr ⟨G.sym s,p.1 (k g)⟩,k g⟩,n⟩)
    exact ⟨i,mem_filter.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,d,sub⟩⟩,s⟩
  choose! f w r using ex
  have inj : Set.InjOn f ↑(line161 C z) := by
    intro i a j b eq
    have n : f i ≠ z := fun t => e (G.sym (t ▸ (mem_filter.mp (w i a)).1))
    exact h.only n (G.sym (r i a)) (mem_inter.mp a).1 (eq.symm ▸ G.sym (r j b)) (mem_inter.mp b).1
  have eq : (line161 C z).image f = R := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr w)
    rw [card_image_of_injOn inj,show R.card = 8 from pencil163 h p x (l m)]
    exact le_of_eq (h.coclique400 C.ind C.sz z q).symm
  have j : y ∈ R := mem_filter.mpr ⟨G.sym (mem_inter.mp m).1,a⟩
  rw [←eq] at j
  obtain ⟨i,u,rfl⟩ := mem_image.mp j
  exact ⟨i,(mem_inter.mp u).2,r i u,G.sym (mem_inter.mp u).1⟩
#print axioms pencil163
#print axioms meet163

end Shortcuts.Horizon.Trade
