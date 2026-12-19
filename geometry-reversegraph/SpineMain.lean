import HingeMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
def pin (A B C : Large G) := A.pts ∩ add B C

omit [Fintype V] [Nonempty V] in
theorem flip84 (A B C : Large G) : pin A B C = pin C B A := by
  ext; simp only [pin,add,mem_sdiff,mem_inter]; tauto

theorem single84 (h : Moore G 57) (a : dist A B = 57) (b : dist B C = 57)
    (n : A ≠ C) : (pin A B C).card = 1 :=
  (wedge h b ((sym B A).trans a) n.symm).2.1

omit [Fintype V] [Nonempty V] in
theorem Three.rev (s : Three A B C D) : Three D C B A :=
  ⟨(sym D C).trans s.cd,(sym C B).trans s.bc,(sym B A).trans s.ab,s.bd.symm,s.ac.symm⟩

theorem Three.far (h : Moore G 57) (s : Three A B C D)
    (p : x ∈ pin A B C) : x ∉ D.pts := by
  obtain ⟨y,q⟩ := card_pos.mp (show 0 < (add B A ∩ add D C).card by
    rw [(s.cells h).2.1]; decide)
  have v : y ∈ pin A B C := by
    simp only [mem_inter,add,mem_sdiff,pin] at q ⊢; tauto
  have e := card_le_one.mp (le_of_eq (single84 h s.ab s.bc s.ac)) x p y v
  exact e.symm ▸ (mem_sdiff.mp (mem_inter.mp q).2).2

theorem Three.edge (h : Moore G 57) (s : Three A B C D) (p : x ∈ pin A B C)
    (q : y ∈ pin B C D) : x ∈ G.N y := by
  obtain ⟨yb,yd⟩ := mem_inter.mp q
  obtain ⟨yD,o⟩ := mem_sdiff.mp yd
  have z : (G.N y ∩ C.pts).card = 8 := h.coclique400 C.ind C.sz y o
  have size : (add B C ∩ add D C).card = 8 := by
    have u := (wedge h ((sym C B).trans s.bc) s.cd s.bd).2.2
    have e : add B C \ D.pts = add B C ∩ add D C := by
      ext; simp only [add,mem_sdiff,mem_inter]; tauto
    have k := card_sdiff_add_card_inter (add B C) D.pts
    rw [e,inter_comm (add B C) D.pts,show (add B C).card = 57 from s.bc] at k
    unfold cross at u
    omega
  have sub : G.N y ∩ C.pts ⊆ add B C ∩ add D C := by
    intro i m
    obtain ⟨u,v⟩ := mem_inter.mp m
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨v,B.ind.away yb u⟩,mem_sdiff.mpr ⟨v,D.ind.away yD u⟩⟩
  have eq := eq_of_subset_of_card_le sub (by omega)
  have m : x ∈ G.N y ∩ C.pts := eq.symm ▸ (show x ∈ add B C ∩ add D C from
    mem_inter.mpr ⟨(mem_inter.mp p).2,mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_inter.mp p).2).1,s.far h p⟩⟩)
  exact (mem_inter.mp m).1

theorem Three.seven (h : Moore G 57) (s : Three A B C D) :
    (add A B ∩ add D C).card = 7 := by
  have f := (s.rev.cells h).2.1
  rw [inter_comm] at f
  have u := s.tables h
  have r := balance82 A B C D
  omega
#print axioms single84
#print axioms Three.far
#print axioms Three.edge
#print axioms Three.seven
end Shortcuts.Horizon.Trade
