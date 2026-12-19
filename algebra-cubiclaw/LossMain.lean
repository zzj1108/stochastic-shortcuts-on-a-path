import RegularityMain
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
local notation "W" => reg132 C x L
def thick133 (C : Large G) (x : V) (L : Finset (Large G)) (k : ℕ) (q : V) :=
  k ≤ ((reg132 C x L).filter fun H => q ∈ H.pts).card

include h s t in
theorem pivots133 (br : B ∈ W) (k : ℕ) (kk : k = 5 ∨ k = 6)
    (sz : 7*k ≤ (W).card + 5) :
    ∃ p ∈ block97 x B, ∃ q ∈ block97 x B, p ≠ q ∧ thick133 C x L k p ∧ thick133 C x L k q := by
  let P := block97 x B
  have wl : W ⊆ L := fun _ m => (mem_filter.mp (mem_filter.mp m).1).1
  have c : P.card = 8 := h.coclique400 B.ind B.sz x (s.out B (wl br))
  let D := (W).erase B
  have low (H : Large G) (m : H ∈ D) : 1 ≤ (P.filter fun p => p ∈ H.pts).card := by
    obtain ⟨n,u⟩ := mem_erase.mp m
    obtain ⟨v,a,b⟩ := meet125 h s (wl br) (wl u) n.symm
    exact card_pos.mpr ⟨v,mem_filter.mpr ⟨a,(mem_inter.mp b).2⟩⟩
  have a := sum_le_sum low
  rw [sum_const,smul_eq_mul,mul_one,←degreeSum131 P D (fun p H => p ∈ H.pts)] at a
  let Y := P.filter (thick133 C x L k)
  have bound (p : V) (m : p ∈ P) :
      (D.filter fun H => p ∈ H.pts).card ≤ (k-2) + (9-k)*(if p ∈ Y then 1 else 0) := by
    have cp := card_le_card (show (W).filter (fun H => p ∈ H.pts) ⊆ L.filter (fun H => p ∈ H.pts)
      from filter_subset_filter _ wl)
    rw [pencil101 h s t (mem_inter.mp m).1] at cp
    unfold D
    rw [filter_erase,card_erase_of_mem (mem_filter.mpr ⟨br,(mem_inter.mp m).2⟩)]
    split
    · omega
    next o =>
      have n : ¬thick133 C x L k p := fun i => o (mem_filter.mpr ⟨m,i⟩)
      unfold thick133 at n
      omega
  have c1 := a.trans (sum_le_sum bound)
  rw [sum_add_distrib,sum_const,smul_eq_mul,c,←mul_sum,sum_boole,Nat.cast_id,
    filter_mem_eq_inter,inter_eq_right.mpr (show Y ⊆ P from filter_subset _ _)] at c1
  have ed : D.card = (W).card-1 := card_erase_of_mem br
  have ct : 1 < Y.card := by rcases kk with rfl|rfl <;> omega
  obtain ⟨p,u,q,v,n⟩ := one_lt_card.mp ct
  exact ⟨p,(mem_filter.mp u).1,q,(mem_filter.mp v).1,n,(mem_filter.mp u).2,(mem_filter.mp v).2⟩

include h s t in
theorem loss133 (f : Large G → Finset (Large G)) (arms : ∀ B ∈ L, ∀ A ∈ f B, Arm107 C x B A)
    (big : 351 ≤ ∑ B ∈ L, (f B).card) :
    ∃ k : ℕ, (k = 5 ∨ k = 6) ∧ 7*k ≤ (W).card + 5 ∧ (W).Nonempty ∧
      (L.filter fun E => (f E).card + k ≤ 8).card ≤ 9 := by
  let F := full119 C x L
  have fl : F ⊆ L := filter_subset _ _
  have bound (B : Large G) (m : B ∈ L) :
      (f B).card ≤ 5 + 2*(if B ∈ F then 1 else 0) := by
    have o : C ∉ f B := fun i => (arms B m C i).ne rfl
    have a := edge96 h (s.tight B m) L (insert C (f B)) s.tight (by
      intro A u
      rcases mem_insert.mp u with rfl|l
      · exact (sym B A).trans (s.tight B m)
      exact (arms B m A l).step)
    rw [card_insert_of_not_mem o] at a
    split
    · omega
    next n =>
      have r : ¬Full115 C x B := fun i => n (mem_filter.mpr ⟨m,i⟩)
      have i : (f B).card ≠ 6 := fun e => r (gap124 h _ (s.out B m) (s.tight B m) s.mem e (arms B m))
      have j : (f B).card ≠ 7 := fun e => r ⟨f B,e,arms B m⟩
      omega
  have a := sum_le_sum bound
  rw [sum_add_distrib,sum_const,smul_eq_mul,t,←mul_sum,sum_boole,Nat.cast_id,
    filter_mem_eq_inter,inter_eq_right.mpr fl] at a
  have lo : 33 ≤ F.card := by omega
  have reg : F.card ≤ (W).card+2 := regular132 h s t lo
  have pos : (W).Nonempty := card_pos.mp (by omega)
  by_cases c : F.card ≤ 38
  · let D := L.filter fun E => (f E).card+5 ≤ 8
    have u (B : Large G) (m : B ∈ L) :
        (f B).card + 2*(if B ∈ D then 1 else 0) ≤ 5 + 2*(if B ∈ F then 1 else 0) := by
      split
      next i => have := (mem_filter.mp i).2; omega
      simpa using bound B m
    have v := sum_le_sum u
    rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,t,←mul_sum,←mul_sum,sum_boole,
      sum_boole,Nat.cast_id,Nat.cast_id,filter_mem_eq_inter,filter_mem_eq_inter,
      inter_eq_right.mpr fl,inter_eq_right.mpr (show D ⊆ L from filter_subset _ _)] at v
    exact ⟨5,.inl rfl,by omega,pos,show D.card ≤ 9 by omega⟩
  let D := L.filter fun E => (f E).card+6 ≤ 8
  have u (B : Large G) (m : B ∈ L) :
      (f B).card + 5*(if B ∈ D then 1 else 0) ≤ 7 := by
    have := bound B m
    split
    next i => have := (mem_filter.mp i).2; omega
    split at this <;> omega
  have v := sum_le_sum u
  rw [sum_add_distrib,sum_const,smul_eq_mul,t,←mul_sum,sum_boole,Nat.cast_id,filter_mem_eq_inter,
      inter_eq_right.mpr (show D ⊆ L from filter_subset _ _)] at v
  exact ⟨6,.inr rfl,by omega,pos,show D.card ≤ 9 by omega⟩
#print axioms pivots133
#print axioms loss133

end Shortcuts.Horizon.Trade
