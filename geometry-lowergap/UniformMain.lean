import StarGapMain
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
local notation "μ" => mate128 C x L
structure Exact153 (C : Large G) (L : Finset (Large G)) : Prop where
  adj : ∀ B ∈ L, dist C B = 57
  all : ∀ B, dist C B = 57 → B ∈ L

variable (f : Exact153 C L)
include h f in
theorem loads153 (o : x ∉ C.pts) : load80 C L x ≤ 6 ∨ load80 C L x = 8 := by
  let P := L.filter fun B => x ∈ add C B
  have l : load80 C L x = P.card := by unfold load80;rw [sum_boole,Nat.cast_id]
  have a : ∀ B ∈ P, dist C B = 57 := fun B m => f.adj B (mem_filter.mp m).1
  have b : ∀ B ∈ P, x ∈ B.pts := fun _ m => (mem_sdiff.mp (mem_filter.mp m).2).1
  have u := eight87 h P o a b
  have n : P.card ≠ 7 := by
    intro i
    obtain ⟨B,j,d,k⟩ := complete123 h (show Seven122 C x P from ⟨o,i,a,b⟩)
    exact j (mem_filter.mpr ⟨f.all B d,mem_sdiff.mpr ⟨k,o⟩⟩)
  omega

include h f in
theorem gap153 : L.card ≤ 342 ∨ L.card = 400 := by
  have v (x : V) (m : x ∈ univ \ C.pts) :
      14*load80 C L x ≤ (load80 C L x)^2 + 48 := by
    rcases loads153 h f (mem_sdiff.mp m).2 with k|k
    · nlinarith
    rw [k];decide
  have g := sum_le_sum v
  obtain ⟨a,b⟩ := moments80 L h f.adj
  rw [←mul_sum,a,sum_add_distrib,b,sum_const,smul_eq_mul,card_sdiff (subset_univ _),
    card_univ,h.order_from_row,C.sz] at g
  have top := degree80 L h f.adj
  by_contra! bad
  have low := bad.1
  have hi : L.card < 400 := by omega
  norm_num at g
  zify at g low hi
  nlinarith

include h f in
theorem uniform153 (sz : L.card = 400) (o : x ∉ C.pts) : load80 C L x = 8 := by
  have cap (i : V) (m : i ∈ univ \ C.pts) : load80 C L i ≤ 8 := by
    have := loads153 h f (mem_sdiff.mp m).2
    omega
  have eq := (moments80 L h f.adj).1
  apply (sum_eq_sum_iff_of_le cap).mp _ x (mem_sdiff.mpr ⟨mem_univ _,o⟩)
  rw [eq,sz,sum_const,smul_eq_mul,card_sdiff (subset_univ _),card_univ,h.order_from_row,C.sz]
  norm_num

omit [Fintype V] [Nonempty V] in
theorem exactHub153 {M : Finset (Large G)} (hub : Hub152 C M)
    (closed : ∀ S ∈ M, ∀ T, dist S T = 57 → T ∈ M) : Exact153 C (M.erase C) := by
  refine ⟨fun A m => hub.2 A (mem_erase.mp m).2 (mem_erase.mp m).1,?_⟩
  intro B d
  exact mem_erase.mpr ⟨fun e => by subst B; simp at d, closed C hub.1 B d⟩
#print axioms gap153
#print axioms uniform153
#print axioms exactHub153

end Shortcuts.Horizon.Trade
