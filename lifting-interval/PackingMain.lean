import SpectrumMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
theorem matching76 (h : Moore G 57) (R : Large G) (a : dist S T = 57)
    (b : dist S U = 57) (ne : T ≠ U) : cross S T R + cross S U R ≤ 58 := by
  let A := R.pts ∩ add S T
  have lo (z : V) (p : z ∈ A) :
      hits G (add S U) z + (if z ∈ U.pts then 1 else 0) = 1 :=
    perfect h b (mem_sdiff.mp (mem_inter.mp p).2).2
  have up (z : V) (p : z ∈ add S U) :
      (A ∩ G.N z).card + (if z ∈ R.pts then 1 else 0) ≤ 1 := by
    rw [inter_comm]
    split
    · next q =>
      have l : (G.N z ∩ A).card = 0 := hits_subset R.ind
        (show A ⊆ R.pts from inter_subset_left) q
      omega
    · have t := perfect h a (mem_sdiff.mp p).2
      have l : (G.N z ∩ A).card ≤ hits G (add S T) z :=
        card_le_card (inter_subset_inter_left (show A ⊆ add S T from inter_subset_right))
      omega
  have l := sum_congr rfl lo
  have u := sum_le_sum up
  have f (B C : Finset V) : B.filter (fun z => z ∈ C) = C ∩ B := by
    ext; simp [and_comm]
  rw [sum_add_distrib,sum_boole,Nat.cast_id,f,sum_const,smul_eq_mul,mul_one] at l
  rw [sum_add_distrib,sum_boole,Nat.cast_id,f,sum_const,smul_eq_mul,mul_one,←transpose] at u
  have sub : (U.pts ∩ A).card ≤ cross S T U :=
    card_le_card (inter_subset_inter_left (show A ⊆ add S T from inter_subset_right))
  have one := (wedge h a b ne).2.1
  unfold dist at b
  unfold hits at l
  unfold freq at u
  change A.card + (R.pts ∩ add S U).card ≤ 58
  omega

theorem unique76 (h : Moore G 57) (sr : S ≠ R) (a : dist S T = 57)
    (b : dist S U = 57) (c : dist T R = 57) (d : dist U R = 57) : T = U := by
  by_contra ne
  have x := (wedge h ((sym T S).trans a) c sr).2.2
  have y := (wedge h ((sym U S).trans b) d sr).2.2
  have t := matching76 h R a b ne
  omega
#print axioms matching76
#print axioms unique76
end Shortcuts.Horizon.Trade
