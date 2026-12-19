import GatesMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
theorem pair96 (h : Moore G 57) (b : dist B C = 57) (L : Finset (Large G))
    (l : ∀ A ∈ L, dist B A = 57) (m : 8 < L.card) :
    ∃ A F : Large G, ∃ x z : V, dist A B = 57 ∧ dist F B = 57 ∧ A ≠ C ∧ F ≠ C ∧
      x ∈ pin A B C ∧ z ∈ pin F B C ∧ x ≠ z := by
  classical
  obtain ⟨A,u,n⟩ : ∃ A ∈ L, A ≠ C := by
    by_contra! q
    have t : L ⊆ {C} := fun i p => mem_singleton.mpr (q i p)
    have r := card_le_card t
    rw [card_singleton] at r
    omega
  have a := (sym A B).trans (l A u)
  obtain ⟨x,p⟩ := card_pos.mp (show 0 < (pin A B C).card by rw [single84 h a b n]; decide)
  obtain ⟨F,v,o⟩ : ∃ F ∈ L, x ∉ F.pts := by
    by_contra! q
    have t := eight87 h L (mem_sdiff.mp (mem_inter.mp p).2).2 l q
    omega
  have f := (sym F B).trans (l F v)
  have k : F ≠ C := fun e => o (e.symm ▸ (mem_sdiff.mp (mem_inter.mp p).2).1)
  obtain ⟨z,r⟩ := card_pos.mp (show 0 < (pin F B C).card by rw [single84 h f b k]; decide)
  exact ⟨A,F,x,z,a,f,n,k,p,r,fun e => o (e.symm ▸ (mem_inter.mp r).1)⟩

theorem edge96 (h : Moore G 57) (b : dist B C = 57) (L K : Finset (Large G))
    (l : ∀ A ∈ L, dist B A = 57) (k : ∀ D ∈ K, dist C D = 57) :
    L.card ≤ 8 ∨ K.card ≤ 8 := by
  by_contra! bad
  obtain ⟨A,F,i,j,a,f,n,m,p,q,ij⟩ := pair96 h b L l bad.1
  obtain ⟨D,E,u,v,d,e,r,t,s,w,uv⟩ := pair96 h ((sym C B).trans b) K k bad.2
  rw [flip84] at s w
  have left : Three A B C D := ⟨a,b,(sym C D).trans d,n,r.symm⟩
  have right : Three F B C D := ⟨f,b,(sym C D).trans d,m,r.symm⟩
  have left' : Three A B C E := ⟨a,b,(sym C E).trans e,n,t.symm⟩
  have right' : Three F B C E := ⟨f,b,(sym C E).trans e,m,t.symm⟩
  exact ij (h.only uv (left.edge h p s) (left'.edge h p w) (right.edge h q s) (right'.edge h q w))
#print axioms pair96
#print axioms edge96
end Shortcuts.Horizon.Trade
