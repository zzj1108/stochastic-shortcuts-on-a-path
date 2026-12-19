import FlagsMain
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

include h s in
theorem hit105 (b : B ∈ L) (a : z ∈ fib102 C x B) (p : y ∈ G.N x) (r : y ∈ B.pts) :
    ∃! u, u ∈ cls103 C x y ∧ u ∈ G.N z := by
  obtain ⟨j,o,q⟩ := parts102 a
  have n : y ≠ z := fun e => q (e ▸ p)
  obtain ⟨u,g,k⟩ := h.via n (fun e => B.ind.away r e j)
  have c := forced81 h (s.tight B b) (mem_sdiff.mpr ⟨r,C.ind.away s.mem p⟩)
    (mem_sdiff.mp a).1 n g k
  exact ⟨u,⟨mem_erase.mpr ⟨fun e => q (e ▸ G.sym k),mem_inter.mpr ⟨g,(mem_sdiff.mp c).1⟩⟩,k⟩,
    fun _ l => h.only n (data103 l.1).2.1 l.2 g k⟩
include h s in
theorem pair105 (b : B ∈ L) (p : y ∈ G.N x) (q : j ∈ G.N x)
    (r : y ∈ B.pts) (m : j ∈ B.pts) (n : y ≠ j)
    (a : u ∈ cls103 C x y) (c : v ∈ cls103 C x j) :
    ∃! z, z ∈ fib102 C x B ∧ z ∈ G.N u ∧ z ∈ G.N v := by
  obtain ⟨au,ay,ac⟩ := data103 a
  obtain ⟨cv,cj,cc⟩ := data103 c
  have ne : u ≠ v := by
    intro e
    subst v
    exact n (h.only au.symm p (G.sym ay) q (G.sym cj))
  obtain ⟨z,g,k⟩ := h.via ne (fun e => C.ind.away ac e cc)
  have l := forced81 h ((sym B C).trans (s.tight B b))
    (mem_sdiff.mpr ⟨ac,(del103 h s b p a).mpr r⟩)
    (mem_sdiff.mpr ⟨cc,(del103 h s b q c).mpr m⟩) ne g k
  have o : z ∉ G.N x := fun e => n ((h.only au.symm p (G.sym ay) e g).trans
    (h.only cv.symm e k q (G.sym cj)))
  exact ⟨z,⟨mem_sdiff.mpr ⟨l,o⟩,g,k⟩,fun _ t => h.only ne t.2.1 t.2.2 g k⟩
#print axioms hit105
#print axioms pair105

end Shortcuts.Horizon.Trade
