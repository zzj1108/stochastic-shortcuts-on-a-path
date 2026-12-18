import ExchangeMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
def cross (S T R : Large G) := (R.pts ∩ add S T).card
variable [Fintype V] [Nonempty V]
theorem transport (h : Moore G 57) (R : Large G) (d : dist S T = 57) :
    dist S R + 7*cross S T R + 8*cross T S R = 456 := by
  have eq (z : V) (_ : z ∈ R.pts) :
      hits G (add S T) z + (if z ∈ add S T then 1 else 0) =
      (if z ∉ S.pts then 1 else 0) + 8*(if z ∈ add T S then 1 else 0) := by
    by_cases p : z ∈ S.pts
    · unfold add
      rw [hits_inside h S.ind T.ind T.sz p]
      by_cases q : z ∈ T.pts <;> simp [p,q]
    · simpa [add,p] using perfect h d p
  have a := sum_congr rfl eq
  have f (A B : Finset V) : A.filter (fun z => z ∈ B) = A ∩ B := by ext; simp
  have g : R.pts.filter (fun z => z ∉ S.pts) = add S R := by ext; simp [add]
  simp only [sum_add_distrib,←mul_sum,sum_boole,Nat.cast_id,f,g] at a
  have b (x : V) (_ : x ∈ add S T) :
      (R.pts ∩ G.N x).card + 8*(if x ∈ R.pts then 1 else 0) = 8 := by
    rw [inter_comm]
    by_cases p : x ∈ R.pts
    · rw [R.ind x p,if_pos p]
    · rw [if_neg p]
      have l : (G.N x ∩ R.pts).card = 8 := h.coclique400 R.ind R.sz x p
      rw [l]
  have c := sum_congr rfl b
  unfold dist at d
  rw [sum_add_distrib,←mul_sum,sum_boole,Nat.cast_id,f,inter_comm (add S T) R.pts,
    sum_const,smul_eq_mul,d,←transpose] at c
  unfold freq at c
  unfold hits at a
  unfold dist cross
  omega

theorem census (h : Moore G 57) (R : Large G) (d : dist S T = 57) :
    ∃ l : ℕ, cross S T R + cross T S R + l = 57 ∧
    dist S R = 8*l + cross S T R ∧ dist T R = 8*l + cross T S R := by
  have a := transport h R d
  have b := transport h R ((sym T S).trans d)
  have t : cross S T R ≤ dist S R := card_le_card (by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_inter.mp hx).1,(mem_sdiff.mp (mem_inter.mp hx).2).2⟩)
  exact ⟨57-cross S T R-cross T S R,by omega,by omega,by omega⟩

theorem wedge (h : Moore G 57) (d : dist S T = 57) (e : dist S R = 57)
    (ne : T ≠ R) : dist T R = 105 ∧ cross S T R = 1 ∧ cross T S R = 49 := by
  obtain ⟨l,a,b,c⟩ := census h R d
  have := gap h ne
  omega

#print axioms transport
#print axioms census
#print axioms wedge
end Shortcuts.Horizon.Trade
