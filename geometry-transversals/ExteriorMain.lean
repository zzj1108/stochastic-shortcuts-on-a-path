import PlaneMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
open scoped Classical
variable {L : Finset (Large G)} {i j k u v w : V}
def ext102 (C : Large G) (x : V) := (univ \ C.pts) \ G.N x
def fib102 (C : Large G) (x : V) (B : Large G) := add C B \ G.N x
variable (h : Moore G 57) (s : Family97 C x L) (t : L.card = 57)

omit [Fintype V] [Nonempty V] in
theorem parts102 (a : z ∈ fib102 C x B) :
    z ∈ B.pts ∧ z ∉ C.pts ∧ z ∉ G.N x :=
  ⟨(mem_sdiff.mp (mem_sdiff.mp a).1).1,(mem_sdiff.mp (mem_sdiff.mp a).1).2,(mem_sdiff.mp a).2⟩
include h s in
theorem sep102 (b : B ∈ L) (d : D ∈ L) (a : z ∈ fib102 C x B) (p : z ∈ D.pts) :
    B = D := by
  by_contra ne
  obtain ⟨r,q,u⟩ := parts102 a
  have j : z ∈ pin B C D := mem_inter.mpr ⟨r,mem_sdiff.mpr ⟨p,q⟩⟩
  rw [← meet97 h (s.tight B b) (s.tight D d) ne s.mem (s.out B b) (s.out D d)] at j
  exact u (mem_inter.mp (mem_inter.mp j).1).1
include h s in
theorem size102 (b : B ∈ L) : (fib102 C x B).card = 49 := by
  have eq : fib102 C x B = add C B \ block97 x B := by
    ext; simp only [fib102,block97,add,mem_sdiff,mem_inter]; tauto
  have sub : block97 x B ⊆ add C B := fun _ p =>
    mem_sdiff.mpr ⟨(mem_inter.mp p).2,C.ind.away s.mem (mem_inter.mp p).1⟩
  rw [eq,card_sdiff sub,show (add C B).card = 57 from s.tight B b,
    show (block97 x B).card = 8 from h.coclique400 B.ind B.sz x (s.out B b)]
include h s t in
theorem cover102 (a : z ∉ C.pts) (q : z ∉ G.N x) :
    ∃! B, B ∈ L ∧ z ∈ fib102 C x B := by
  have dis : Set.PairwiseDisjoint (↑L : Set (Large G)) (fib102 C x) := by
    intro B b D d n
    exact disjoint_left.mpr fun _ p r => n (sep102 h s b d p (parts102 r).1)
  have eq : L.biUnion (fib102 C x) = ext102 C x := by
    apply eq_of_subset_of_card_le
    · intro y m
      obtain ⟨B,_,j⟩ := mem_biUnion.mp m
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(parts102 j).2.1⟩,(parts102 j).2.2⟩
    have sub : G.N x ⊆ univ \ C.pts := fun _ p => mem_sdiff.mpr ⟨mem_univ _,C.ind.away s.mem p⟩
    rw [ext102,card_sdiff sub,card_sdiff (subset_univ _),card_univ,h.order_from_row,C.sz,h.deg,
      card_biUnion dis,sum_congr rfl (fun _ b => size102 h s b),sum_const,smul_eq_mul,t]
    decide
  have m : z ∈ ext102 C x := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,a⟩,q⟩
  rw [← eq] at m
  obtain ⟨B,b,r⟩ := mem_biUnion.mp m
  exact ⟨B,⟨b,r⟩,fun _ c => sep102 h s c.1 b c.2 (parts102 r).1⟩
#print axioms size102
#print axioms sep102
#print axioms cover102

end Shortcuts.Horizon.Trade
