import MatchingMain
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

structure Arm107 (C : Large G) (x : V) (B A : Large G) : Prop where
  step : dist B A = 57
  ne : C ≠ A
  take : x ∈ A.pts
variable (b : B ∈ L) (g : Arm107 C x B A)

include h s b g in
theorem pick107 (d : D ∈ L) (n : B ≠ D) :
    ∃! z, z ∈ fib102 C x D ∧ z ∈ A.pts := by
  have f : Three A B C D := ⟨(sym A B).trans g.step,(sym B C).trans (s.tight B b),
    s.tight D d,g.ne.symm,n⟩
  have e : (A.pts ∩ add C D).card = 1 := (f.rev.tables h).2.2.2
  obtain ⟨z,r⟩ := card_pos.mp (show 0 < (A.pts ∩ add C D).card by omega)
  obtain ⟨a,l⟩ := mem_inter.mp r
  exact ⟨z,⟨mem_sdiff.mpr ⟨l,fun p => A.ind.away g.take p a⟩,a⟩,
    fun _ j => card_le_one.mp e.le _ (mem_inter.mpr ⟨j.2,(mem_sdiff.mp j.1).1⟩) _ r⟩
include h s b g in
theorem base107 (d : D ∈ L) (n : B ≠ D)
    (a : z ∈ fib102 C x D) (r : z ∈ A.pts) (p : y ∈ G.N x) (q : y ∈ G.N z) :
    y ∈ B.pts ∧ y ∉ D.pts := by
  have o : z ∉ B.pts := fun e => n (sep102 h s d b a e).symm
  have ne : x ≠ z := fun e => (parts102 a).2.1 (e ▸ s.mem)
  exact ⟨(mem_sdiff.mp (forced81 h g.step (mem_sdiff.mpr ⟨g.take,s.out B b⟩)
    (mem_sdiff.mpr ⟨r,o⟩) ne p q)).1,D.ind.away (parts102 a).1 q⟩
include h s t b g in
theorem exhaust107 (m : z ∈ add B A) (n : z ≠ x) :
    ∃ D ∈ L, B ≠ D ∧ z ∈ fib102 C x D := by
  have o : z ∉ C.pts := fun e => n (card_le_one.mp (single84 h (s.tight B b) g.step g.ne).le
    _ (mem_inter.mpr ⟨e,m⟩) _ (mem_inter.mpr ⟨s.mem,mem_sdiff.mpr ⟨g.take,s.out B b⟩⟩))
  obtain ⟨D,⟨d,r⟩,_⟩ := cover102 h s t o (fun e => A.ind.away g.take e (mem_sdiff.mp m).1)
  exact ⟨D,d,fun e => (mem_sdiff.mp m).2 (e.symm ▸ (parts102 r).1),r⟩
#print axioms pick107
#print axioms base107
#print axioms exhaust107

end Shortcuts.Horizon.Trade
