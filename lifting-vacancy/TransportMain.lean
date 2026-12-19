import PencilRowsMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
open scoped Classical
variable {L : Finset (Large G)} {i j k u v w : V}
variable (h : Moore G 57) (s : Family97 C x L) (t : L.card = 57)
variable (b : B ∈ L) (g : Arm107 C x B A)
variable {H J K M : Large G} {p q r a c : V}
include h s t in
theorem reverse126 (d : Dir111 C x L B A p q)
    (k' : Dir111 C x L H K j q) (e : E ∈ L)
    (pe : p ∈ block97 x E) (je : j ∈ block97 x E)
    (be : B ≠ E) (eh : E ≠ H) (bh : B ≠ H)
    (pj : p ≠ j) (pq : p ≠ q) (jq : j ≠ q)
    (fe : Full115 C x E) : Dir111 C x L B A q p := by
  obtain ⟨i,a'⟩ := inverse115 h s t d d.atY
  obtain ⟨z,c'⟩ := inverse115 h s t k' k'.atY
  obtain ⟨J,r,_,_,ji,jz,_,_⟩ := join111 h s t a' c' bh
  have iz : i ≠ z := by
    intro l
    subst z
    exact a'.diff h s (same109 h s d.base k'.base bh a'.atY c'.atY d.atY k'.atY)
  have sub : block97 x E \ {p,j} ⊆ block97 x J := by
    intro v m
    obtain ⟨ve,o⟩ := mem_sdiff.mp m
    have vp : v ≠ p := fun a => o (mem_insert.mpr (Or.inl a))
    have vj : v ≠ j := fun a => o (mem_insert.mpr (Or.inr (mem_singleton.mpr a)))
    have vh : v ∉ H.pts := fun l => vj (same109 h s e k'.base eh ve
      (mem_inter.mpr ⟨(mem_inter.mp ve).1,l⟩) je k'.atP)
    have qv : q ≠ v := fun l => vh (l ▸ (mem_inter.mp k'.atY).2)
    obtain ⟨D,⟨l,dq,dv⟩,_⟩ := plane101 h s t (mem_inter.mp d.atY).1 (mem_inter.mp ve).1 qv
    obtain ⟨F,f⟩ := realize115 h s t e fe ve pe vp
    obtain ⟨M,u,mi,mz,mv⟩ := move125 h s t d f k' je a' c' be eh bh pj pq jq vh l dq dq dv
    have eq := (plane101 h s t (mem_inter.mp a'.atY).1 (mem_inter.mp c'.atY).1 iz).unique
      ⟨u,mi,mz⟩ ⟨r,ji,jz⟩
    exact mem_inter.mpr ⟨(mem_inter.mp ve).1,eq ▸ mv⟩
  have eq : E = J := by
    by_contra n
    have l := card_le_card (show block97 x E \ {p,j} ⊆ block97 x E ∩ block97 x J from
      fun _ m => mem_inter.mpr ⟨(mem_sdiff.mp m).1,sub m⟩)
    rw [meet101 h s e r n,card_sdiff (insert_subset pe (singleton_subset_iff.mpr je)),
      show (block97 x E).card = 8 from h.coclique400 E.ind E.sz x (s.out E e)] at l
    simp [pj] at l
  subst J
  have ip := same109 h s d.base e be a'.atY (mem_inter.mpr ⟨(mem_inter.mp a'.atY).1,ji⟩) d.atP pe
  exact ip ▸ a'
#print axioms reverse126

end Shortcuts.Horizon.Trade
