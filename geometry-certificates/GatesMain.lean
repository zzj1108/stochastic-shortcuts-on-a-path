import PencilMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
theorem allDelete95 (h : Moore G 57) (b : dist C B = 57) (a : dist B A = 57)
    (n : C ≠ A) (p : x ∈ pin C B A) (d : dist C D = 57) : x ∉ D.pts := by
  by_cases k : B=D
  · subst D; exact (mem_sdiff.mp (mem_inter.mp p).2).2
  have s : Three A B C D := ⟨(sym A B).trans a,(sym B C).trans b,d,n.symm,k⟩
  exact s.far h (show x ∈ pin A B C by rw [flip84]; exact p)

theorem degree95 (h : Moore G 57) (L : Finset (Large G))
    (t : ∀ D ∈ L, dist C D = 57) (r : extends88 C B) : L.card ≤ 57 := by
  obtain ⟨b,A,a,n⟩ := r
  obtain ⟨x,p⟩ := card_pos.mp (show 0 < (pin C B A).card by
    rw [single84 h b a n]; decide)
  exact deletion89 h (mem_inter.mp p).1 L t (fun D u => allDelete95 h b a n p (t D u))

theorem twoLayer95 (h : Moore G 57) (L : Finset (Large G))
    (t : ∀ D ∈ L, dist C D = 57) (big : 58 ≤ L.card)
    (b : dist C B = 57) (a : dist B A = 57) : A = C := by
  by_contra n
  have l := degree95 h L t (show extends88 C B from ⟨b,A,a,Ne.symm n⟩)
  omega
#print axioms allDelete95
#print axioms degree95
#print axioms twoLayer95
end Shortcuts.Horizon.Trade
