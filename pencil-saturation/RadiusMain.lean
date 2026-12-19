import PinsMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
theorem shared87 (h : Moore G 57) (a : dist S T = 57) (b : dist S U = 57)
    (n : T ≠ U) (p : x ∈ add S T) (q : x ∈ add S U) :
    add T S ∩ add U S = G.N x ∩ S.pts := by
  have w := (wedge h a b n).2.2
  have v := card_sdiff_add_card_inter (add T S) U.pts
  have eq : add T S \ U.pts = add T S ∩ add U S := by
    ext i; simp only [add,mem_sdiff,mem_inter]; tauto
  rw [eq,inter_comm (add T S) U.pts,show (add T S).card=57 from (sym T S).trans a] at v
  unfold cross at w
  have r := h.coclique400 S.ind S.sz x (mem_sdiff.mp p).2
  symm
  apply eq_of_subset_of_card_le _ (by omega)
  intro y t
  obtain ⟨e,m⟩ := mem_inter.mp t
  exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨m,T.ind.away (mem_sdiff.mp p).1 e⟩,
    mem_sdiff.mpr ⟨m,U.ind.away (mem_sdiff.mp q).1 e⟩⟩

theorem eight87 (h : Moore G 57) (L : Finset (Large G)) (o : x ∉ S.pts)
    (tight : ∀ T ∈ L, dist S T = 57) (takeX : ∀ T ∈ L, x ∈ T.pts) :
    L.card ≤ 8 := by
  classical
  let P := G.N x ∩ S.pts
  let f := fun T : Large G => add T S \ P
  have sub (T : Large G) (t : T ∈ L) : P ⊆ add T S := by
    intro z p
    exact mem_sdiff.mpr ⟨(mem_inter.mp p).2,T.ind.away (takeX T t) (mem_inter.mp p).1⟩
  have pc : P.card = 8 := h.coclique400 S.ind S.sz x o
  have size (T : Large G) (t : T ∈ L) : (f T).card = 49 := by
    unfold f
    rw [card_sdiff (sub T t),pc,show (add T S).card=57 from (sym T S).trans (tight T t)]
  have dis : Set.PairwiseDisjoint (↑L : Set (Large G)) f := by
    intro T t U u ne
    have eq := shared87 h (tight T t) (tight U u) ne
      (mem_sdiff.mpr ⟨takeX T t,o⟩) (mem_sdiff.mpr ⟨takeX U u,o⟩)
    apply disjoint_left.mpr
    intro z a b
    have r := mem_inter.mpr ⟨(mem_sdiff.mp a).1,(mem_sdiff.mp b).1⟩
    rw [eq] at r
    exact (mem_sdiff.mp a).2 r
  have bd : L.biUnion f ⊆ S.pts \ P := by
    intro z p
    obtain ⟨T,_,m⟩ := mem_biUnion.mp p
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp m).1).1,(mem_sdiff.mp m).2⟩
  have l := card_le_card bd
  rw [card_biUnion dis,sum_congr rfl size,sum_const,smul_eq_mul,
    card_sdiff (show P ⊆ S.pts from inter_subset_right),S.sz,pc] at l
  omega
#print axioms shared87
#print axioms eight87
end Shortcuts.Horizon.Trade
