import CarrierMain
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
variable (d : Dir111 C x L B A p y) (e : Dir111 C x L E F p j)

def agree112 (C : Large G) (x : V) (A F : Large G) (v : V) :=
  ∃ u ∈ cls103 C x v, u ∉ A.pts ∧ u ∉ F.pts
include h s t d e in
theorem transfer112 (ne : B ≠ E) (m : D ∈ L) (l : y ∈ D.pts) (k : j ∈ D.pts)
    (vp : v ∈ block97 x D) : agree112 C x A F v := by
  obtain ⟨J,r,_,_,a,c,_,z,u,i,o,_⟩ := join111 h s t d e ne
  have n : y ≠ j := by
    intro eq
    subst j
    exact d.diff h s (same109 h s d.base e.base ne d.atY e.atY d.atP e.atP)
  have eq := (plane101 h s t (mem_inter.mp d.atY).1 (mem_inter.mp e.atY).1 n).unique
    ⟨m,l,k⟩ ⟨r,a,c⟩
  subst J
  obtain ⟨w,⟨t',b'⟩,_⟩ := hit105 h s m u (mem_inter.mp vp).1 (mem_inter.mp vp).2
  exact ⟨w,t',A.ind.away i b',F.ind.away o b'⟩
include h s d e in
theorem six112 (ne : B ≠ E) (m : D ∈ L) (l : y ∈ D.pts) (k : j ∈ D.pts) :
    (block97 x D \ (B.pts ∪ E.pts)).card = 6 := by
  have yd : y ∈ block97 x D := mem_inter.mpr ⟨(mem_inter.mp d.atY).1,l⟩
  have jd : j ∈ block97 x D := mem_inter.mpr ⟨(mem_inter.mp e.atY).1,k⟩
  have yo : y ∉ E.pts := fun r => d.diff h s (same109 h s d.base e.base ne d.atY
    (mem_inter.mpr ⟨(mem_inter.mp d.atY).1,r⟩) d.atP e.atP)
  have jo : j ∉ B.pts := fun r => e.diff h s (same109 h s d.base e.base ne
    (mem_inter.mpr ⟨(mem_inter.mp e.atY).1,r⟩) e.atY d.atP e.atP)
  have n : y ≠ j := fun r => yo (r.symm ▸ (mem_inter.mp e.atY).2)
  have eq : block97 x D \ (B.pts ∪ E.pts) = block97 x D \ {y,j} := by
    ext u
    simp only [mem_sdiff,mem_union,mem_insert,mem_singleton]
    apply and_congr_right
    intro v
    have a := (mem_inter.mp v).1
    have f : u ∈ B.pts ↔ u = y :=
      ⟨fun r => same109 h s d.base m (fun g => jo (g.symm ▸ k))
        (mem_inter.mpr ⟨a,r⟩) v d.atY yd,fun r => r.symm ▸ (mem_inter.mp d.atY).2⟩
    have g : u ∈ E.pts ↔ u = j :=
      ⟨fun r => same109 h s e.base m (fun g => yo (g.symm ▸ l))
        (mem_inter.mpr ⟨a,r⟩) v e.atY jd,fun r => r.symm ▸ (mem_inter.mp e.atY).2⟩
    rw [f,g]
  rw [eq,card_sdiff (insert_subset yd (singleton_subset_iff.mpr jd)),
    show (block97 x D).card = 8 from h.coclique400 D.ind D.sz x (s.out D m)]
  simp [n]
#print axioms transfer112
#print axioms six112

end Shortcuts.Horizon.Trade
