import ClosureMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
structure Three (A B C D : Large G) : Prop where
  ab : dist A B = 57
  bc : dist B C = 57
  cd : dist C D = 57
  ac : A ≠ C
  bd : B ≠ D

omit [Fintype V] [Nonempty V] in
theorem balance82 (A B C D : Large G) :
    (add A B ∩ add D C).card + cross A B D =
      (add A B ∩ add C D).card + cross A B C := by
  have p := card_sdiff_add_card_inter (C.pts ∩ add A B) D.pts
  have q := card_sdiff_add_card_inter (D.pts ∩ add A B) C.pts
  have eq (S T : Large G) : (S.pts ∩ add A B) \ T.pts = add A B ∩ add T S := by
    ext; simp only [mem_sdiff,mem_inter,add]; tauto
  have same : (C.pts ∩ add A B) ∩ D.pts = (D.pts ∩ add A B) ∩ C.pts := by
    ext; simp only [mem_inter]; tauto
  rw [eq,same] at p
  rw [eq] at q
  unfold cross
  omega

theorem Three.tables (h : Moore G 57) (s : Three A B C D) :
    cross A B C = 49 ∧ cross B A C = 1 ∧ cross A B D = 43 ∧ cross B A D = 1 := by
  have a := wedge h ((sym B A).trans s.ab) s.bc s.ac
  have b := wedge h ((sym C B).trans s.bc) s.cd s.bd
  have c := row105 h ((sym B A).trans s.ab) b.1
  have d := (profile79 h (((Reduced.first s.ab).more s.bc s.ac).more s.cd s.bd)).2.2
  rw [sym D A] at d
  omega

theorem Three.cells (h : Moore G 57) (s : Three A B C D) :
    (add B A ∩ add C D).card = 1 ∧ (add B A ∩ add D C).card = 1 ∧
    6 ≤ (add A B ∩ add D C).card ∧ (add A B ∩ add D C).card ≤ 7 := by
  have l := s.tables h
  have p := balance82 A B C D
  have q := balance82 B A C D
  have u : (add B A ∩ add D C).card ≤ cross B A C := by
    apply card_le_card
    intro x hx
    exact mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hx).2).1,(mem_inter.mp hx).1⟩
  have v : (add A B ∩ add C D).card ≤ cross C D B := by
    apply card_le_card
    intro x hx
    exact mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hx).1).1,(mem_inter.mp hx).2⟩
  have w := wedge h s.cd ((sym C B).trans s.bc) s.bd.symm
  obtain ⟨z,r,_⟩ := closure81 h s.ab ((sym D C).trans s.cd) (by omega)
  have := card_pos.mpr (show (add B A ∩ add C D).Nonempty from ⟨z,r⟩)
  omega
#print axioms balance82
#print axioms Three.tables
#print axioms Three.cells
end Shortcuts.Horizon.Trade
