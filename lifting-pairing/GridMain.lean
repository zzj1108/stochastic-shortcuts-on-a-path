import SpineMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
structure Four (A B C D E : Large G) : Prop where
  left : Three A B C D
  right : Three B C D E

theorem Three.len (h : Moore G 57) (s : Three A B C D) : dist A D = 147 := by
  have r := (profile79 h (((Reduced.first s.ab).more s.bc s.ac).more s.cd s.bd)).2.2
  rw [sym A D]; omega

theorem Four.len (h : Moore G 57) (s : Four A B C D E) : dist A E = 180 := by
  have a := s.left
  have r := (profile79 h ((((Reduced.first a.ab).more a.bc a.ac).more a.cd a.bd).more
    s.right.cd s.right.bd)).2.2
  rw [sym A E]; omega

omit [Fintype V] [Nonempty V] in
theorem cap85 (A B D E : Large G) :
    (add A B ∩ add D E).card ≤ cross D E B := by
  apply card_le_card
  intro i p
  exact mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp p).1).1,(mem_inter.mp p).2⟩

theorem Four.sizes (h : Moore G 57) (s : Four A B C D E) :
    2 ≤ (add B A ∩ add D E).card ∧ (add A B ∩ add E D).card ≤ 8 := by
  have r := row147 h ((sym B A).trans s.left.ab) (s.right.len h)
  have t := s.left.tables h
  have e := s.len h
  have q := balance82 B A D E
  have f := balance82 A B D E
  have z := cap85 A B D E
  have k := (wedge h ((sym C B).trans s.left.bc) s.left.cd s.left.bd).1
  have u := row105 h s.right.cd ((sym D B).trans k)
  have l := (sym E B).trans (s.right.len h)
  omega

theorem Four.repeatPoint (h : Moore G 57) (s : Four A B C D E) :
    ∃ x, x ∈ pin A B C ∧ x ∈ pin C D E := by
  by_contra no
  have low (i : V) (p : i ∈ add B A ∩ add D E) :
      6 ≤ (G.N i ∩ (add A B ∩ add E D)).card := by
    simp only [mem_inter,add,mem_sdiff] at p
    have o : i ∉ C.pts := fun u => no ⟨i,mem_inter.mpr ⟨p.1.1,mem_sdiff.mpr ⟨u,p.1.2⟩⟩,
      mem_inter.mpr ⟨u,mem_sdiff.mpr p.2⟩⟩
    rw [←overlap83 p.1.1 p.2.1 B D]
    have a := loss83 h (trace83 B i) s.left.bc p.1.2 o
    have b := loss83 h (trace83 B i) s.left.cd o p.2.2
    rw [inter_self,show (trace83 B i).card=8 from h.coclique400 B.ind B.sz i p.1.2] at a
    omega
  obtain ⟨num,cap⟩ := s.sizes h
  obtain ⟨i,p,j,q,ne⟩ := one_lt_card.mp num
  have a := low i p
  have b := low j q
  have l := collision83 h (add A B ∩ add E D) ne
  omega
#print axioms Four.len
#print axioms Four.sizes
#print axioms Four.repeatPoint
end Shortcuts.Horizon.Trade
