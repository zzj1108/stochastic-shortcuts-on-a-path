import BalanceMain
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
structure Seven122 (B : Large G) (x : V) (L : Finset (Large G)) : Prop where
  out : x ∉ B.pts
  sz : L.card = 7
  step : ∀ A ∈ L, dist B A = 57
  take : ∀ A ∈ L, x ∈ A.pts
def rem122 (B : Large G) (x : V) (L : Finset (Large G)) (z : V) :=
  quota121 B x z - mult97 L z
variable (r' : Seven122 B x L)
include h r' in
theorem le122 (z : V) : mult97 L z ≤ quota121 B x z := by
  unfold mult97
  rw [sum_boole,Nat.cast_id]
  have top := card_le_card (filter_subset (fun A : Large G => z ∈ A.pts) L)
  rw [r'.sz] at top
  unfold quota121
  by_cases j : z ∈ G.N x
  · have eq : (L.filter fun A => z ∈ A.pts) = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨A,a⟩
      exact A.ind.away (r'.take A (mem_filter.mp a).1) j (mem_filter.mp a).2
    rw [eq,card_empty]; omega
  by_cases p : z ∈ B.pts
  · rw [if_pos ⟨p,j⟩]; omega
  by_cases n : z = x
  · subst z
    have eq : hits G (block97 x B) x = 8 := by
      rw [hits,inter_eq_right.mpr (show block97 x B ⊆ G.N x from inter_subset_left)]
      exact h.coclique400 B.ind B.sz x r'.out
    rw [eq]; omega
  by_cases ex : (L.filter fun A => z ∈ A.pts).Nonempty
  · obtain ⟨A,a⟩ := ex
    obtain ⟨m,q⟩ := mem_filter.mp a
    obtain ⟨y,k,l⟩ := h.via (Ne.symm n) j
    have yb := forced81 h (r'.step A m) (mem_sdiff.mpr ⟨r'.take A m,r'.out⟩)
      (mem_sdiff.mpr ⟨q,p⟩) (Ne.symm n) k l
    have pos : 0 < hits G (block97 x B) z :=
      card_pos.mpr ⟨y,mem_inter.mpr ⟨l,mem_inter.mpr ⟨k,(mem_sdiff.mp yb).1⟩⟩⟩
    have one : (L.filter fun D => z ∈ D.pts).card ≤ 1 := by
      apply card_le_one.mpr
      intro D d E e
      obtain ⟨dd,dz⟩ := mem_filter.mp d
      obtain ⟨ee,ez⟩ := mem_filter.mp e
      apply Classical.byContradiction
      intro de
      have h1 := single84 h ((sym D B).trans (r'.step D dd)) (r'.step E ee) de
      exact n (card_le_one.mp h1.le z (mem_inter.mpr ⟨dz,mem_sdiff.mpr ⟨ez,p⟩⟩)
        x (mem_inter.mpr ⟨r'.take D dd,mem_sdiff.mpr ⟨r'.take E ee,r'.out⟩⟩))
    omega
  rw [not_nonempty_iff_eq_empty.mp ex,card_empty]; omega

include h r' in
theorem eq122 (z : V) : rem122 B x L z + mult97 L z = quota121 B x z :=
  Nat.sub_add_cancel (le122 h r' z)

include h r' in
theorem row122 (z : V) :
    (∑ y ∈ G.N z, rem122 B x L y) + 8*rem122 B x L z = 8 := by
  have a := sum_congr (s₁ := G.N z) rfl (fun y _ => eq122 h r' y)
  rw [sum_add_distrib] at a
  have l := sum_congr (s₁ := L) rfl (fun D _ => row99 h D z)
  rw [sum_add_distrib,←mul_sum,←count97,sum_const,smul_eq_mul,r'.sz] at l
  change (∑ y ∈ G.N z, mult97 L y) + 8*mult97 L z = 7*8 at l
  have q := balance121 h r'.out z
  have c := eq122 h r' z
  linarith
#print axioms le122
#print axioms row122

end Shortcuts.Horizon.Trade
