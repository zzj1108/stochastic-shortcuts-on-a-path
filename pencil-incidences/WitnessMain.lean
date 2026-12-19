import FanMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
theorem Four.outside93 (h : Moore G 57) (s : Four A B C D E) :
    (add C A ∩ add C E).card = 3 := by
  obtain ⟨x,p,q⟩ := s.repeatPoint h
  have u := (mem_inter.mp q).1
  have v := (mem_inter.mp q).2
  have w := (mem_inter.mp p).1
  have keep : A.pts ∩ add C D ⊆ E.pts := by
    intro i t
    obtain ⟨a,b⟩ := mem_inter.mp t
    by_contra no
    have g := shared87 h ((sym D C).trans s.right.bc) s.right.cd s.right.bd
      (mem_sdiff.mpr ⟨u,(mem_sdiff.mp v).2⟩) v
    have j : i ∈ add C D ∩ add E D :=
      mem_inter.mpr ⟨b,mem_sdiff.mpr ⟨(mem_sdiff.mp b).1,no⟩⟩
    rw [g] at j
    exact A.ind.away w (mem_inter.mp j).1 a
  have old : (A.pts ∩ add C D).card = 1 := (s.left.rev.tables h).2.2.2
  have first : (A.pts ∩ add D E).card = 3 := by
    have a := row147 h s.right.cd ((sym D A).trans (s.left.len h))
    have b := (sym E A).trans (s.len h)
    change cross D E A = 3
    omega
  have eq : (A.pts ∩ add D E) ∩ C.pts = {x} := by
    ext i
    rw [mem_singleton]
    constructor
    · intro m
      exact card_le_one.mp (le_of_eq (single84 h s.right.bc s.right.cd s.right.bd)) i
        (mem_inter.mpr ⟨(mem_inter.mp m).2,(mem_inter.mp (mem_inter.mp m).1).2⟩) x q
    · rintro rfl; exact mem_inter.mpr ⟨mem_inter.mpr ⟨w,v⟩,u⟩
  have e := card_sdiff_add_card_inter (A.pts ∩ add D E) C.pts
  rw [eq,card_singleton,first] at e
  have a : (add C A ∩ add C E) ∩ D.pts = A.pts ∩ add C D := by
    ext i
    have m : i ∈ A.pts ∩ add C D → i ∈ E.pts := fun t => keep t
    simp only [mem_inter,add,mem_sdiff] at m ⊢
    tauto
  have b : (add C A ∩ add C E) \ D.pts = (A.pts ∩ add D E) \ C.pts := by
    ext; simp only [mem_inter,add,mem_sdiff]; tauto
  have l := card_sdiff_add_card_inter (add C A ∩ add C E) D.pts
  rw [a,b,old] at l
  omega

theorem Four.core93 (h : Moore G 57) (s : Four A B C D E) :
    ((A.pts ∩ E.pts) ∩ C.pts).card = 217 ∧ (add A C ∩ add E C).card = 27 := by
  have a := card_sdiff_add_card_inter E.pts A.pts
  rw [E.sz,show (E.pts \ A.pts).card=180 from s.len h,inter_comm] at a
  have b := card_sdiff_add_card_inter (A.pts ∩ E.pts) C.pts
  rw [show (A.pts ∩ E.pts) \ C.pts = add C A ∩ add C E by ext; simp only [add,mem_sdiff,mem_inter]; tauto,
    s.outside93 h] at b
  have d := (wedge h ((sym B A).trans s.left.ab) s.left.bc s.left.ac).1
  have e := (wedge h ((sym D C).trans s.right.bc) s.right.cd s.right.bd).1
  have r := card_sdiff_add_card_inter C.pts E.pts
  have t := card_sdiff_add_card_inter (C.pts ∩ E.pts) A.pts
  have l := card_sdiff_add_card_inter (add A C) E.pts
  rw [C.sz,show (C.pts \ E.pts).card=105 from (sym E C).trans e] at r
  rw [show (C.pts ∩ E.pts) ∩ A.pts = (A.pts ∩ E.pts) ∩ C.pts by ext; simp only [mem_inter]; tauto] at t
  rw [show add A C \ E.pts = add A C ∩ add E C by ext; simp only [add,mem_sdiff,mem_inter]; tauto,
    show add A C ∩ E.pts = (C.pts ∩ E.pts) \ A.pts by ext; simp only [add,mem_sdiff,mem_inter]; tauto,
    show (add A C).card=105 from d] at l
  omega
#print axioms Four.outside93
#print axioms Four.core93
end Shortcuts.Horizon.Trade
