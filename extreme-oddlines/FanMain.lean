import ReturnMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
theorem Four.link92 (h : Moore G 57) (s : Four A B C D E) (p : x ∈ pin A B C)
    (q : y ∈ pin B C D) (r : z ∈ back91 A B D E \ C.pts) : z ∈ G.N y := by
  obtain ⟨i,a,b⟩ := s.repeatPoint h
  have e := card_le_one.mp (le_of_eq (single84 h s.left.ab s.left.bc s.left.ac)) x p i a
  subst i
  have n : x ≠ z := fun t => (mem_sdiff.mp r).2 (t ▸ (mem_inter.mp b).1)
  have o := (mem_inter.mp (mem_sdiff.mp r).1)
  have m : x ∈ add B A := (mem_inter.mp ((flip84 A B C) ▸ p : x ∈ pin C B A)).2
  have l := h.via n (fun t => A.ind.away (mem_inter.mp p).1 t (mem_sdiff.mp o.1).1)
  obtain ⟨u,v,w⟩ := l
  have uB := forced81 h ((sym B A).trans s.left.ab) m o.1 n v w
  have uD := forced81 h s.right.cd (mem_inter.mp b).2 o.2 n v w
  have k : u ∈ pin B C D := mem_inter.mpr ⟨(mem_sdiff.mp uB).1,mem_sdiff.mpr
    ⟨(mem_sdiff.mp uD).1,C.ind.away (mem_inter.mp b).1 v⟩⟩
  have g := card_le_one.mp (le_of_eq (single84 h s.right.ab s.right.bc s.right.ac)) u k y q
  exact g ▸ G.sym w

theorem Four.seven92 (h : Moore G 57) (s : Four A B C D E) :
    (add A B ∩ add E D).card = 7 := by
  obtain ⟨x,p,t⟩ := s.repeatPoint h
  have l : (add A B ∩ add D C).card = 7 := s.left.seven h
  have u := balance82 A B D E
  have v := s.left.tables h
  have a := row147 h ((sym B A).trans s.left.ab) (s.right.len h)
  have ae := s.len h
  have ce : (add A B ∩ add D E).card = 0 := by
    by_contra ne
    obtain ⟨i,m⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
    obtain ⟨ib,ie⟩ := mem_inter.mp m
    have k := (mem_sdiff.mp ib).1
    by_cases o : i ∈ C.pts
    · have j : i ∈ pin C D E := mem_inter.mpr ⟨o,ie⟩
      have eq := card_le_one.mp (le_of_eq (single84 h s.right.bc s.right.cd s.right.bd)) i j x t
      exact (mem_sdiff.mp (mem_inter.mp p).2).2 (eq ▸ k)
    have a1 : i ∈ add C B ∩ add D E := mem_inter.mpr ⟨mem_sdiff.mpr ⟨k,o⟩,ie⟩
    have sub : i ∈ add A B ∩ add C B := mem_inter.mpr ⟨ib,(mem_inter.mp a1).1⟩
    have g := shared87 h ((sym B A).trans s.left.ab) s.left.bc s.left.ac
        (show x ∈ add B A from mem_sdiff.mpr ⟨(mem_inter.mp p).1,(mem_sdiff.mp (mem_inter.mp p).2).2⟩)
        (mem_inter.mp p).2
    rw [g] at sub
    exact E.ind.away (mem_sdiff.mp (mem_inter.mp t).2).1 (mem_inter.mp sub).1 (mem_sdiff.mp ie).1
  omega
#print axioms Four.link92
#print axioms Four.seven92
end Shortcuts.Horizon.Trade
