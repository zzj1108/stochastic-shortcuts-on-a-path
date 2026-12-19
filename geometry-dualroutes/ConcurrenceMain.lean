import RigidityMain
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
def on114 (_x y j v : V) (L : Finset (Large G)) :=
  ∃ D ∈ L, y ∈ D.pts ∧ j ∈ D.pts ∧ v ∈ D.pts

variable (d : Dir111 C x L B A p y) (e : Dir111 C x L E F p j)

include h s t d e in
theorem locus114 (ne : B ≠ E) (vp : v ∈ G.N x) (vb : v ∉ B.pts) (ve : v ∉ E.pts) :
    on114 x y j v L ↔ agree112 C x A F v := by
  constructor
  · rintro ⟨D,m,l,k,o⟩
    exact transfer112 h s t d e ne m l k (mem_inter.mpr ⟨vp,o⟩)
  intro a
  obtain ⟨D,m,_,_,l,k,_⟩ := join111 h s t d e ne
  exact ⟨D,m,l,k,reflect113 h s t d e ne m l k vp vb ve a⟩

include h s t d e in
theorem concur114 (ne : B ≠ E) (nh : E ≠ H) (nb : B ≠ H)
    (e' : Dir111 C x L E F q u) (k' : Dir111 C x L H K q w)
    (d' : Dir111 C x L B A r i) (k'' : Dir111 C x L H K r z)
    (vp : v ∈ G.N x) (vb : v ∉ B.pts) (ve : v ∉ E.pts) (vh : v ∉ H.pts)
    (m : on114 x y j v L) (n : on114 x u w v L) : on114 x i z v L := by
  obtain ⟨a,l,o,f⟩ := (locus114 h s t d e ne vp vb ve).mp m
  obtain ⟨c,k,g',j'⟩ := (locus114 h s t e' k' nh vp ve vh).mp n
  have eq := (mark108 h s t e.base e.arm vp ve).unique ⟨l,f⟩ ⟨k,g'⟩
  exact (locus114 h s t d' k'' nb vp vb vh).mpr ⟨a,l,o,eq.symm ▸ j'⟩
#print axioms locus114
#print axioms concur114

end Shortcuts.Horizon.Trade
