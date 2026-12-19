import ResidualMain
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
include h in
theorem complete123 (rr : Seven122 B x L) :
    ∃ A : Large G, A ∉ L ∧ dist B A = 57 ∧ x ∈ A.pts := by
  let P := univ.filter (fun z => rem122 B x L z = 1)
  have bit (z : V) : rem122 B x L z = if z ∈ P then 1 else 0 := by
    have l := row122 h rr z
    simp only [P,mem_filter,mem_univ,true_and]
    split <;> omega
  have e (z : V) : hits G P z + 8*(if z ∈ P then 1 else 0) = 8 := by
    have a := row122 h rr z
    rw [sum_congr rfl (fun y _ => bit y),sum_boole,Nat.cast_id,bit z] at a
    exact a
  have ind : Independent G P := by
    intro z p
    have a := e z
    rw [if_pos p] at a
    change hits G P z = 0
    omega
  have sz : P.card = 400 := by
    have a := sum_congr (s₁ := univ) rfl (fun z _ => e z)
    rw [sum_add_distrib,h.hits_first,←mul_sum,sum_boole,Nat.cast_id,sum_const,
      smul_eq_mul,card_univ,h.order_from_row] at a
    simp at a
    omega

  have eq (z : V) : (if z ∈ P then 1 else 0) + mult97 L z = quota121 B x z := by
    rw [← bit z]; exact eq122 h rr z
  have xp : x ∈ P := by
    have a := eq x
    have f : mult97 L x = 7 := by
      rw [mult97,sum_boole,Nat.cast_id,filter_eq_self.mpr rr.take,rr.sz]
    have d : hits G (block97 x B) x = 8 := by
      rw [hits,inter_eq_right.mpr (show block97 x B ⊆ G.N x from inter_subset_left)]
      exact h.coclique400 B.ind B.sz x rr.out
    by_contra o
    rw [if_neg o,f,quota121,d] at a
    omega
  have r : (B.pts ∩ P).card = 343 := by
    have a := sum_congr (s₁ := B.pts) rfl (fun z m => (congrArg (fun t : ℕ =>
      t + 7*(if z ∈ block97 x B then 1 else 0)) (eq z)).trans (split121 B x z))
    have l (A : Large G) (m : A ∈ L) : (B.pts ∩ A.pts).card = 343 := by
      have b := card_sdiff_add_card_inter B.pts A.pts
      rw [B.sz,show (B.pts \ A.pts).card=57 from (sym A B).trans (rr.step A m)] at b
      omega
    have f (Q : Finset V) : B.pts.filter (fun y => y ∈ Q) = B.pts ∩ Q := by ext; simp
    have zero (z : V) (m : z ∈ B.pts) : hits G (block97 x B) z = 0 := by
      have sub : G.N z ∩ block97 x B ⊆ G.N z ∩ B.pts :=
        inter_subset_inter (Subset.refl _) inter_subset_right
      have h' := card_le_card sub
      rw [B.ind z m] at h'
      exact Nat.eq_zero_of_le_zero h'
    simp only [sum_add_distrib,←mul_sum,sum_boole,Nat.cast_id,f,inter_self,B.sz,
      count97 L B.pts,sum_congr rfl l,rr.sz,sum_const,smul_eq_mul,sum_eq_zero zero] at a
    rw [inter_eq_right.mpr (show block97 x B ⊆ B.pts from inter_subset_right),
      show (block97 x B).card=8 from h.coclique400 B.ind B.sz x rr.out] at a
    omega
  let A : Large G := ⟨P,ind,sz⟩
  have d : (P \ B.pts).card = 57 := by
    have i := card_sdiff_add_card_inter P B.pts
    rw [sz,inter_comm] at i
    omega
  refine ⟨A,?_,d,xp⟩
  intro m
  obtain ⟨z,q⟩ := card_pos.mp (show 0 < ((P \ B.pts).erase x).card by
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨xp,rr.out⟩),d];decide)
  obtain ⟨n,k⟩ := mem_erase.mp q
  obtain ⟨zp,zo⟩ := mem_sdiff.mp k
  have pos : 0 < mult97 L z := by
    rw [mult97,sum_boole,Nat.cast_id]
    exact card_pos.mpr ⟨A,mem_filter.mpr ⟨m,zp⟩⟩
  have sm : hits G (block97 x B) z ≤ 1 := by
    apply card_le_one.mpr
    intro v a w b
    exact h.only n (mem_inter.mp a).1 (mem_inter.mp (mem_inter.mp a).2).1
      (mem_inter.mp b).1 (mem_inter.mp (mem_inter.mp b).2).1
  have e' := eq z
  rw [if_pos zp,quota121,if_neg (fun a => zo a.1)] at e'
  omega
#print axioms complete123

end Shortcuts.Horizon.Trade
