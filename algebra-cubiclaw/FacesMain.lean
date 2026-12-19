import PackingMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
theorem slope77 (h : Moore G 57) (R : Large G) (d : dist S T = 57) (k : ℕ) :
    16*k*cross S T R ≤ cross S T R*(cross S T R-1) +
      k*(k+1)*(57-cross T S R) := by
  let C := R.pts ∩ add S T
  let P := add T S \ R.pts
  have sz : P.card = 57-cross T S R := by
    have a := card_sdiff_add_card_inter (add T S) R.pts
    rw [inter_comm,show (add T S).card = 57 from (sym T S).trans d] at a
    unfold cross
    change (add T S \ R.pts).card = _
    omega
  have small : C ⊆ T.pts := fun _ p => (mem_sdiff.mp (mem_inter.mp p).2).1
  have first : ∑ z ∈ P, hits G C z = C.card * 8 := by
    have l (x : V) (p : x ∈ C) : (P ∩ G.N x).card = 8 := by
      obtain ⟨r,t⟩ := mem_inter.mp p
      obtain ⟨t',o⟩ := mem_sdiff.mp t
      have eq : P ∩ G.N x = G.N x ∩ S.pts := by
        ext z
        simp only [P,add,mem_sdiff,mem_inter]
        exact ⟨fun m => ⟨m.2,m.1.1.1⟩,fun m =>
          ⟨⟨⟨m.2,T.ind.away t' m.1⟩,R.ind.away r m.1⟩,m.1⟩⟩
      rw [eq]
      exact h.coclique400 S.ind S.sz x o
    change ∑ z ∈ P, freq G C z = _
    rw [transpose,sum_congr rfl l,sum_const,smul_eq_mul]
  have u (z : V) (_ : z ∈ P) :
      2*k*hits G C z + hits G C z ≤ (hits G C z)^2 + k*(k+1) := by
    rcases Nat.lt_or_ge k (hits G C z) with p|p <;> nlinarith
  have v (z : V) (_ : z ∈ univ \ P) : hits G C z ≤ (hits G C z)^2 := by
    rcases Nat.eq_zero_or_pos (hits G C z) with p|p <;> nlinarith
  have a := sum_le_sum u
  rw [sum_add_distrib,←mul_sum,first,sum_add_distrib,sum_const,smul_eq_mul,sz] at a
  have b := sum_le_sum v
  have c := sum_sdiff (f:=hits G C) (subset_univ P)
  have e := sum_sdiff (f:=fun z => (hits G C z)^2) (subset_univ P)
  rw [h.hits_first,first] at c
  have g := h.hits_second C
  change 16*k*C.card ≤ C.card*(C.card-1) + _
  have j : C.card*(C.card-1)+C.card=C.card*C.card := by
    rw [Nat.mul_sub]; simp; exact Nat.sub_add_cancel (by nlinarith [Nat.eq_zero_or_pos C.card])
  nlinarith [Nat.zero_le (inside G C)]
#print axioms slope77
end Shortcuts.Horizon.Trade
