import BlocksMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
def block97 (x : V) (B : Large G) := G.N x ∩ B.pts

theorem meet97 (h : Moore G 57) (b : dist C B = 57) (d : dist C D = 57)
    (ne : B ≠ D) (p : x ∈ C.pts) (o : x ∉ B.pts) (q : x ∉ D.pts) :
    block97 x B ∩ block97 x D = pin B C D := by
  ext y
  constructor
  · intro m
    simp only [block97,mem_inter] at m
    exact mem_inter.mpr ⟨m.1.2,mem_sdiff.mpr ⟨m.2.2,C.ind.away p m.1.1⟩⟩
  intro m
  have eq := shared87 h b d ne
    (mem_sdiff.mpr ⟨(mem_inter.mp m).1,(mem_sdiff.mp (mem_inter.mp m).2).2⟩) (mem_inter.mp m).2
  have r : x ∈ add B C ∩ add D C := mem_inter.mpr ⟨mem_sdiff.mpr ⟨p,o⟩,mem_sdiff.mpr ⟨p,q⟩⟩
  rw [eq] at r
  have j := G.sym (mem_inter.mp r).1
  exact mem_inter.mpr ⟨mem_inter.mpr ⟨j,(mem_inter.mp m).1⟩,
    mem_inter.mpr ⟨j,(mem_sdiff.mp (mem_inter.mp m).2).1⟩⟩

def mult97 (L : Finset (Large G)) (y : V) : ℕ :=
  ∑ B ∈ L, if y ∈ B.pts then 1 else 0

omit [Fintype V] [Nonempty V] in
theorem count97 (L : Finset (Large G)) (P : Finset V) :
    ∑ y ∈ P, mult97 L y = ∑ B ∈ L, (P ∩ B.pts).card := by
  unfold mult97
  rw [sum_comm]
  apply sum_congr rfl
  intro B _
  rw [sum_boole,Nat.cast_id]; congr 1

structure Family97 (C : Large G) (x : V) (L : Finset (Large G)) : Prop where
  mem : x ∈ C.pts
  tight : ∀ B ∈ L, dist C B = 57
  out : ∀ B ∈ L, x ∉ B.pts

variable {L : Finset (Large G)}
theorem Family97.cap (h : Moore G 57) (s : Family97 C x L) (p : y ∈ G.N x) :
    mult97 L y ≤ 8 := by
  unfold mult97
  rw [sum_boole,Nat.cast_id]
  exact eight87 h _ (C.ind.away s.mem p) (fun B m => s.tight B (mem_filter.mp m).1)
    (fun _ m => (mem_filter.mp m).2)

theorem Family97.mass (h : Moore G 57) (s : Family97 C x L) :
    ∑ y ∈ G.N x, mult97 L y = L.card*8 := by
  rw [count97,sum_congr rfl (fun B p => h.coclique400 B.ind B.sz x (s.out B p)),
    sum_const,smul_eq_mul]

theorem Family97.row (h : Moore G 57) (s : Family97 C x L) (p : B ∈ L) :
    ∑ y ∈ block97 x B, mult97 L y = L.card+7 := by
  classical
  have a (D : Large G) (t : D ∈ L) :
      (block97 x B ∩ D.pts).card = 1 + if D=B then 7 else 0 := by
    by_cases e : D=B
    · subst D
      rw [if_pos rfl,inter_eq_left.mpr (show block97 x B ⊆ B.pts from inter_subset_right)]
      exact h.coclique400 B.ind B.sz x (s.out B p)
    have j : block97 x B ∩ D.pts = block97 x B ∩ block97 x D := by
      ext; simp only [block97,mem_inter]; tauto
    rw [if_neg e,j,meet97 h (s.tight B p) (s.tight D t) (Ne.symm e) s.mem (s.out B p) (s.out D t)]
    exact single84 h ((sym B C).trans (s.tight B p)) (s.tight D t) (Ne.symm e)
  rw [count97,sum_congr rfl a,sum_add_distrib]
  simp [p]
#print axioms meet97
#print axioms Family97.row
#print axioms Family97.mass
#print axioms Family97.cap
end Shortcuts.Horizon.Trade
