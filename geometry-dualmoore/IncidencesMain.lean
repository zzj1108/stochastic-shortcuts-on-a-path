import ReductionMain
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
theorem collisions131 {α β : Type} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (D : Finset β) (R : α → β → Prop) [∀ i j, Decidable (R i j)]
    (one : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → (D.filter fun l => R i l ∧ R j l).card ≤ 1) :
    (∑ l ∈ D, ((P.filter fun i => R i l).card * ((P.filter fun i => R i l).card - 1))) ≤
      P.card * (P.card-1) := by
  let f := fun i j l => if R i l ∧ R j l then 1 else (0:ℕ)
  have col (l : β) :
      (P.filter fun i => R i l).card * ((P.filter fun i => R i l).card - 1) =
        ∑ i ∈ P, ∑ j ∈ P.erase i, f i j l := by
    let T := P.filter fun i => R i l
    have a (i : α) (m : i ∈ P) : (∑ j ∈ P.erase i, f i j l) = if R i l then T.card-1 else 0 := by
      by_cases r : R i l
      ·
        simp only [f,r,true_and,sum_boole,Nat.cast_id,if_true]
        rw [filter_erase,card_erase_of_mem (mem_filter.mpr ⟨m,r⟩)]
      simp [f,r]
    rw [sum_congr rfl (fun i m => a i m),← sum_filter,sum_const,smul_eq_mul]
  rw [sum_congr rfl (fun l _ => col l),sum_comm]
  apply le_trans (b := ∑ _i ∈ P, (P.card-1))
  · refine sum_le_sum fun i m => ?_
    rw [sum_comm]
    apply le_trans (b := ∑ _j ∈ P.erase i, 1)
    · refine sum_le_sum fun j n => ?_
      simp only [f,sum_boole,Nat.cast_id]
      exact one i m j (mem_erase.mp n).2 (mem_erase.mp n).1.symm
    simp [card_erase_of_mem m]
  simp

theorem degreeSum131 {α β : Type} (P : Finset α) (D : Finset β)
    (R : α → β → Prop) [∀ i j, Decidable (R i j)] :
    (∑ i ∈ P, (D.filter fun l => R i l).card) =
      ∑ l ∈ D, (P.filter fun i => R i l).card := by
  simpa only [sum_boole,Nat.cast_id] using
    (sum_comm (s := P) (t := D) (f := fun i l => if R i l then 1 else (0:ℕ)))

theorem bounds131 {α β : Type} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (D : Finset β) (R : α → β → Prop) [∀ i j, Decidable (R i j)]
    (one : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → (D.filter fun l => R i l ∧ R j l).card ≤ 1)
    (dual : ∀ l ∈ D, ∀ k ∈ D, l ≠ k → (P.filter fun i => R i l ∧ R i k).card ≤ 1) :
    (D.card ≤ 24 → (∀ i ∈ P, 7 ≤ (D.filter fun l => R i l).card) → P.card ≤ 4) ∧
    (D.card ≤ 9 → (∀ i ∈ P, 4 ≤ (D.filter fun l => R i l).card) → P.card ≤ 6) := by
  constructor
  · intro sz low
    by_contra! n
    obtain ⟨Q,sub,c⟩ := exists_subset_card_eq (show 5 ≤ P.card by omega)
    have a := collisions131 Q D R (fun i m j l => one i (sub m) j (sub l))
    have b := sum_le_sum (s := Q) fun i m => low i (sub m)
    rw [sum_const,smul_eq_mul,degreeSum131 Q D R,c] at b
    rw [c] at a
    have k (u : ℕ) : 2*u ≤ 2 + u*(u-1) := by
      by_cases z : u < 2
      · omega
      have := Nat.mul_le_mul_left (u-1) (show 2 ≤ u by omega)
      rw [Nat.mul_comm (u-1) u] at this
      omega
    have y := sum_le_sum (s := D) fun l _ => k (Q.filter fun i => R i l).card
    rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at y
    omega
  intro sz low
  have a := collisions131 D P (fun l i => R i l) dual
  have b := sum_le_sum (s := P) fun i m => Nat.mul_le_mul (low i m) (Nat.sub_le_sub_right (low i m) 1)
  rw [sum_const,smul_eq_mul] at b
  have c := Nat.mul_le_mul sz (Nat.sub_le_sub_right sz 1)
  exact Nat.le_of_mul_le_mul_right (show P.card * 12 ≤ 6 * 12 from (b.trans a).trans c) (by decide)
#print axioms bounds131

end Shortcuts.Horizon.Trade
