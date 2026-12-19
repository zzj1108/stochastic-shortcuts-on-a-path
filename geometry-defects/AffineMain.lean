import SelectionMain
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

include h s t in
theorem through108 (p : y ∈ G.N x) (B : Large G) :
    ∃ D ∈ L, B ≠ D ∧ y ∈ D.pts := by
  let P := L.filter fun D => y ∈ D.pts
  have eq : P.card = 8 := pencil101 h s t p
  have j : 0 < (P.erase B).card := by
    by_cases e : B ∈ P
    · rw [card_erase_of_mem e,eq]; decide
    rw [erase_eq_of_not_mem e,eq]; decide
  obtain ⟨D,d⟩ := card_pos.mp j
  obtain ⟨n,m⟩ := mem_erase.mp d
  exact ⟨D,(mem_filter.mp m).1,n.symm,(mem_filter.mp m).2⟩
include h s t b g in
theorem mark108 (p : y ∈ G.N x) (o : y ∉ B.pts) :
    ∃! u, u ∈ cls103 C x y ∧ u ∉ A.pts := by
  obtain ⟨D,d,n,j⟩ := through108 h s t p B
  obtain ⟨z,⟨a,r⟩,_⟩ := pick107 h s b g d n
  obtain ⟨u,⟨m,q⟩,_⟩ := hit105 h s d a p j
  have v (w : V) (l : w ∈ cls103 C x y) : w ∈ B.pts := by
    by_contra e
    exact o ((del103 h s b p l).mp e)
  have k := A.ind.away r q
  refine ⟨u,⟨m,k⟩,?_⟩
  rintro w ⟨l,f⟩
  by_contra nwu
  have e := forced81 h ((sym A B).trans g.step) (mem_sdiff.mpr ⟨v w l,f⟩)
    (mem_sdiff.mpr ⟨v u m,k⟩) nwu (G.sym (data103 l).2.1) (G.sym (data103 m).2.1)
  exact A.ind.away g.take p (mem_sdiff.mp e).1
include h s t b g in
theorem align108 (p : y ∈ G.N x) (o : y ∉ B.pts) (m : u ∈ cls103 C x y)
    (k : u ∉ A.pts) (d : D ∈ L) (j : y ∈ D.pts)
    (a : z ∈ fib102 C x D) (r : z ∈ A.pts) : u ∈ G.N z := by
  obtain ⟨v,⟨l,q⟩,_⟩ := hit105 h s d a p j
  exact (mark108 h s t b g p o |>.unique ⟨l,A.ind.away r q⟩ ⟨m,k⟩) ▸ q
#print axioms mark108
#print axioms align108

end Shortcuts.Horizon.Trade
