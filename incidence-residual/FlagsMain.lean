import ClassesMain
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

include h in
omit [Fintype V] [Nonempty V] in
theorem parent104 (a : z ∈ fib102 C x B) (m : x ∈ C.pts) :
    ∃! y, y ∈ G.N x ∧ y ∈ G.N z := by
  have n : x ≠ z := fun e => (parts102 a).2.1 (e ▸ m)
  obtain ⟨y,p,q⟩ := h.via n (parts102 a).2.2
  exact ⟨y,⟨p,q⟩,fun _ r => h.only n r.1 r.2 p q⟩
include h s in
theorem one104 (b : B ∈ L) (a : z ∉ C.pts) (o : z ∉ B.pts) :
    ∃! w, w ∈ add C B ∧ w ∈ G.N z := by
  have e := perfect h (s.tight B b) a
  rw [if_neg o,add_zero] at e
  change (G.N z ∩ add C B).card = 1 at e
  obtain ⟨w,p⟩ := card_pos.mp (show 0 < (G.N z ∩ add C B).card by omega)
  exact ⟨w,And.symm (mem_inter.mp p),fun _ j =>
    card_le_one.mp e.le _ (mem_inter.mpr (And.symm j)) _ p⟩
include h s in
theorem flag104 (b : B ∈ L) (p : y ∈ G.N x) (o : y ∉ B.pts) :
    ∃! z, z ∈ fib102 C x B ∧ z ∈ G.N y := by
  obtain ⟨z,⟨a,q⟩,u⟩ := one104 h s b (C.ind.away s.mem p) o
  exact ⟨z,⟨mem_sdiff.mpr ⟨a,fun e => h.triangle p e q⟩,q⟩,
    fun _ j => u _ ⟨(mem_sdiff.mp j.1).1,j.2⟩⟩
include h s t in
theorem coords104 (a : z ∉ C.pts) (q : z ∉ G.N x) :
    ∃! r : Large G × V, r.1 ∈ L ∧ z ∈ fib102 C x r.1 ∧
      r.2 ∈ G.N x ∧ r.2 ∉ r.1.pts ∧ z ∈ G.N r.2 := by
  obtain ⟨B,⟨b,m⟩,u⟩ := cover102 h s t a q
  obtain ⟨y,⟨p,j⟩,v⟩ := parent104 h m s.mem
  exact ⟨(B,y),⟨b,m,p,B.ind.away (parts102 m).1 j,G.sym j⟩,
    fun _ r => Prod.ext (u _ ⟨r.1,r.2.1⟩) (v _ ⟨r.2.2.1,G.sym r.2.2.2.2⟩)⟩
#print axioms parent104
#print axioms flag104
#print axioms coords104

end Shortcuts.Horizon.Trade
