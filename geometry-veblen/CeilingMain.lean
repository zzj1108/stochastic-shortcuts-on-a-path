import LinksMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
theorem deletion89 (h : Moore G 57) (p : x ∈ C.pts)
    (L : Finset (Large G)) (adj : ∀ B ∈ L, dist C B = 57)
    (omitX : ∀ B ∈ L, x ∉ B.pts) : L.card ≤ 57 := by
  have low (B : Large G) (m : B ∈ L) : (G.N x ∩ add C B).card = 8 := by
    have a : G.N x ∩ add C B = G.N x ∩ B.pts := by
      ext y
      simp only [add,mem_inter,mem_sdiff]
      exact ⟨fun z => ⟨z.1,z.2.1⟩,fun z => ⟨z.1,z.2,C.ind.away p z.1⟩⟩
    rw [a]
    exact h.coclique400 B.ind B.sz x (omitX B m)
  have up (y : V) (m : y ∈ G.N x) : load80 C L y ≤ 8 := by
    unfold load80
    rw [sum_boole,Nat.cast_id]
    exact eight87 h _ (C.ind.away p m) (fun B v => adj B (mem_filter.mp v).1)
      (fun B v => (mem_sdiff.mp (mem_filter.mp v).2).1)
  have a := sum_le_sum up
  rw [mass80,sum_congr rfl low,sum_const,sum_const,smul_eq_mul,smul_eq_mul,h.deg] at a
  omega

theorem arms89 (h : Moore G 57) (L : Finset (Large G))
    (arms : ∀ B ∈ L, extends88 C B) : L.card ≤ 57 := by
  classical
  by_cases m : L.Nonempty
  · obtain ⟨D,r⟩ := m
    obtain ⟨d,E,e,ce⟩ := arms D r
    obtain ⟨x,p⟩ := card_pos.mp (show 0 < (pin C D E).card by
      rw [single84 h d e ce]; decide)
    apply deletion89 h (mem_inter.mp p).1 L (fun B u => (arms B u).1)
    intro B t
    by_cases l : B=D
    · subst B; exact (mem_sdiff.mp (mem_inter.mp p).2).2
    obtain ⟨b,A,a,ca⟩ := arms B t
    exact (mem_sdiff.mp (mem_inter.mp (common88 h b d e l ce p a ca)).2).2
  · rw [not_nonempty_iff_eq_empty.mp m]; simp
#print axioms deletion89
#print axioms arms89
end Shortcuts.Horizon.Trade
