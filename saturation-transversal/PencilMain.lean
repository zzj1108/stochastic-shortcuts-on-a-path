import WitnessMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
def group94 (C A : Large G) (y : V) := G.N y ∩ add C A

theorem Four.group94_size (h : Moore G 57) (s : Four A B C D E)
    (q : y ∈ pin B C D) : (group94 C A y).card = 7 := by
  obtain ⟨x,p,_⟩ := s.repeatPoint h
  have e := s.left.edge h p q
  have o := A.ind.away (mem_inter.mp p).1 (G.sym e)
  have j := h.coclique400 A.ind A.sz y o
  have eq : (G.N y ∩ A.pts) ∩ C.pts = {x} := by
    ext z
    rw [mem_singleton]
    constructor
    · intro t
      obtain ⟨u,v⟩ := mem_inter.mp t
      obtain ⟨w,m⟩ := mem_inter.mp u
      have l : z ∈ pin A B C := mem_inter.mpr ⟨m,mem_sdiff.mpr
        ⟨v,B.ind.away (mem_inter.mp q).1 w⟩⟩
      exact card_le_one.mp (le_of_eq (single84 h s.left.ab s.left.bc s.left.ac)) z l x p
    · rintro rfl
      exact mem_inter.mpr ⟨mem_inter.mpr ⟨e,(mem_inter.mp p).1⟩,(mem_sdiff.mp (mem_inter.mp p).2).1⟩
  have b := card_sdiff_add_card_inter (G.N y ∩ A.pts) C.pts
  rw [eq,card_singleton,j,show (G.N y ∩ A.pts) \ C.pts = group94 C A y by
    ext; simp only [mem_inter,mem_sdiff,group94,add]; tauto] at b
  omega

theorem Four.meet94 (h : Moore G 57) (s : Four A B C D E)
    (q : y ∈ pin B C D) : (group94 C A y ∩ group94 C E y).card = 1 := by
  suffices eq : group94 C A y ∩ group94 C E y = back91 A B D E \ C.pts by
    rw [eq]; exact (s.return91 h).2.1
  obtain ⟨x,p,_⟩ := s.repeatPoint h
  ext z
  constructor
  · intro v
    have l := (mem_inter.mp (mem_inter.mp v).1).1
    have b := B.ind.away (mem_inter.mp q).1 l
    have d := D.ind.away (mem_sdiff.mp (mem_inter.mp q).2).1 l
    simp only [group94,back91,mem_inter,add,mem_sdiff] at v ⊢
    tauto
  · intro r
    have g := s.link92 h p q r
    simp only [group94,back91,mem_inter,add,mem_sdiff] at r ⊢
    tauto

theorem Four.disjoint94 (h : Moore G 57) (s : Four A B C D E)
    (t : Four F B C D E) (n : A ≠ F) (q : y ∈ pin B C D) :
    Disjoint (group94 C A y) (group94 C F y) := by
  obtain ⟨x,p,r⟩ := s.repeatPoint h
  have u := common88 h ((sym C B).trans s.left.bc) s.left.cd s.right.cd s.left.bd
    s.right.bd r ((sym B F).trans t.left.ab) t.left.ac.symm
  apply disjoint_left.mpr
  intro z a f
  obtain ⟨w,v⟩ := mem_inter.mp a
  have o := B.ind.away (mem_inter.mp q).1 w
  have m : z ∈ pin A B F := mem_inter.mpr ⟨(mem_sdiff.mp v).1,
    mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_inter.mp f).2).1,o⟩⟩
  have l : x ∈ pin A B F := mem_inter.mpr ⟨(mem_inter.mp p).1,(mem_inter.mp u).2⟩
  have e := card_le_one.mp (le_of_eq (single84 h s.left.ab ((sym B F).trans t.left.ab) n)) z m x l
  exact (mem_sdiff.mp v).2 (e.symm ▸ (mem_inter.mp u).1)
#print axioms Four.group94_size
#print axioms Four.meet94
#print axioms Four.disjoint94
end Shortcuts.Horizon.Trade
