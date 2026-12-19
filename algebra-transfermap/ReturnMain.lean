import BridgeMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
def back91 (A B D E : Large G) := add B A ∩ add D E

theorem Four.floor91 (h : Moore G 57) (s : Four A B C D E)
    (p : x ∈ back91 A B D E) (o : x ∉ C.pts) :
    6 ≤ (G.N x ∩ (add A B ∩ add E D)).card := by
  simp only [back91,mem_inter,add,mem_sdiff] at p
  rw [←overlap83 p.1.1 p.2.1 B D]
  have a := loss83 h (trace83 B x) s.left.bc p.1.2 o
  have b := loss83 h (trace83 B x) s.left.cd o p.2.2
  rw [inter_self,show (trace83 B x).card=8 from h.coclique400 B.ind B.sz x p.1.2] at a
  omega

theorem Four.return91 (h : Moore G 57) (s : Four A B C D E) :
    (back91 A B D E ∩ C.pts).card = 1 ∧ (back91 A B D E \ C.pts).card = 1 ∧
    (back91 A B D E).card = 2 := by
  obtain ⟨i,u,v⟩ := s.repeatPoint h
  have eq : back91 A B D E ∩ C.pts = {i} := by
    ext w
    rw [mem_singleton]
    constructor
    · intro m
      apply card_le_one.mp (le_of_eq (single84 h s.left.ab s.left.bc s.left.ac)) w _ i u
      simp only [pin,back91,mem_inter,mem_sdiff,add] at m ⊢
      tauto
    · rintro rfl
      simp only [pin,back91,mem_inter,mem_sdiff,add] at u v ⊢
      tauto
  have cap : (back91 A B D E \ C.pts).card ≤ 1 := by
    rw [card_le_one]
    intro a p b q
    by_contra ne
    have f := s.floor91 h (mem_sdiff.mp p).1 (mem_sdiff.mp p).2
    have g := s.floor91 h (mem_sdiff.mp q).1 (mem_sdiff.mp q).2
    have t := collision83 h (add A B ∩ add E D) ne
    have r := (s.sizes h).2
    omega
  have l : 2 ≤ (back91 A B D E).card := (s.sizes h).1
  have b := card_sdiff_add_card_inter (back91 A B D E) C.pts
  rw [eq,card_singleton] at b ⊢
  omega
#print axioms Four.floor91
#print axioms Four.return91
end Shortcuts.Horizon.Trade
