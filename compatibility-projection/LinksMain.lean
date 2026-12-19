import RadiusMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
def extends88 (C B : Large G) : Prop :=
  dist C B = 57 ∧ ∃ A, dist B A = 57 ∧ C ≠ A

theorem common88 (h : Moore G 57) (b : dist C B = 57) (d : dist C D = 57)
    (e : dist D E = 57) (ne : B ≠ D) (ce : C ≠ E) (p : x ∈ pin C D E)
    (a : dist B A = 57) (ca : C ≠ A) : x ∈ pin C B A := by
  have t : Four A B C D E :=
    ⟨⟨(sym A B).trans a,(sym B C).trans b,d,ca.symm,ne⟩,
     ⟨(sym B C).trans b,d,e,ne,ce⟩⟩
  obtain ⟨y,u,v⟩ := t.repeatPoint h
  have eq := card_le_one.mp (le_of_eq (single84 h d e ce)) x p y v
  rw [eq,flip84 C B A]
  exact u

theorem inner88 (h : Moore G 57) (b : dist C B = 57) (d : extends88 C D)
    (ne : B ≠ D) (L : Finset (Large G)) (adj : ∀ A ∈ L, dist B A = 57)
    (away : C ∉ L) : L.card ≤ 7 := by
  classical
  obtain ⟨cd,E,e,ce⟩ := d
  obtain ⟨x,p⟩ := card_pos.mp (show 0 < (pin C D E).card by
    rw [single84 h cd e ce]; decide)
  by_cases l : L.Nonempty
  · obtain ⟨Y,m⟩ := l
    have f (A : Large G) (u : A ∈ L) : x ∈ pin C B A :=
      common88 h b cd e ne ce p (adj A u) (fun q => away (q.symm ▸ u))
    have o := (mem_sdiff.mp (mem_inter.mp (f Y m)).2).2
    have r : ∀ T ∈ insert C L, dist B T = 57 := by
      intro T t
      rcases mem_insert.mp t with rfl|u
      · exact (sym B T).trans b
      exact adj T u
    have q : ∀ T ∈ insert C L, x ∈ T.pts := by
      intro T t
      rcases mem_insert.mp t with rfl|u
      · exact (mem_inter.mp p).1
      exact (mem_sdiff.mp (mem_inter.mp (f T u)).2).1
    have g := eight87 h _ o r q
    rw [card_insert_of_not_mem away] at g
    omega
  · rw [not_nonempty_iff_eq_empty.mp l]; simp
#print axioms common88
#print axioms inner88
end Shortcuts.Horizon.Trade
