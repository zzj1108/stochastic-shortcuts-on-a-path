import OverlapMain
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V}

structure Large (G : Net V) where
  pts : Finset V
  ind : Independent G pts
  sz : pts.card = 400

def add (S T : Large G) := T.pts \ S.pts
def dist (S T : Large G) := (add S T).card
theorem sym (S T : Large G) : dist S T = dist T S := sizes T.sz S.sz
@[simp] theorem self (S : Large G) : dist S S = 0 := by simp [dist,add]
theorem same {S T : Large G} (e : S.pts = T.pts) : S=T := by
  cases S; cases T; simp_all

variable [Fintype V] [Nonempty V]
theorem gap (h : Moore G 57) {S T : Large G} (ne : S ≠ T) :
    dist S T = 57 ∨ 100 ≤ dist S T := by
  have a := overlap_gap h S.ind S.sz T.ind T.sz (fun e => ne (same e.symm))
  have b := card_sdiff_add_card_inter T.pts S.pts
  rw [T.sz] at b
  unfold dist add
  omega

def loss (S T : Large G) (z : V) :=
  (hits G (add S T) z)^2 + 1 - (2*hits G (add S T) z + if z ∈ add S T then 1 else 0)

omit [Fintype V] [Nonempty V] in
theorem local_eq (S T : Large G) (z : V) :
    loss S T z + (2*hits G (add S T) z + if z ∈ add S T then 1 else 0) =
    (hits G (add S T) z)^2 + 1 := by
  apply Nat.sub_add_cancel
  split
  · next p =>
    rw [hits_subset T.ind (show add S T ⊆ T.pts from sdiff_subset) (mem_sdiff.mp p).1]
    decide
  · nlinarith [sq_nonneg ( (hits G (add S T) z : ℤ) - 1)]

theorem variance (h : Moore G 57) (S T : Large G) :
    (∑ z ∈ univ \ S.pts, loss S T z) + 107*dist S T = dist S T ^ 2 + 2850 := by
  have a := outer_first h S.ind S.sz T.ind T.sz
  have b := outer_second h S.ind S.sz T.ind T.sz
  have c := sum_congr (show univ \ S.pts = univ \ S.pts from rfl) (fun z _ => local_eq S T z)
  have e : ((univ \ S.pts).filter (fun z => z ∈ add S T)) = add S T := by
    ext z; simp [add]
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_boole,e,Nat.cast_id,
    sum_add_distrib,sum_const,smul_eq_mul,card_sdiff (subset_univ _),card_univ,
    h.order_from_row,S.sz] at c
  unfold dist
  unfold add at c ⊢
  omega

theorem perfect (h : Moore G 57) {S T : Large G} (d : dist S T = 57)
    {z : V} (o : z ∉ S.pts) :
    hits G (add S T) z + (if z ∈ T.pts then 1 else 0) = 1 := by
  have a := variance h S T
  rw [d] at a
  have b : ∑ y ∈ univ \ S.pts, loss S T y = 0 := by omega
  have c := (sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (loss S T i))).mp b z
    (mem_sdiff.mpr ⟨mem_univ _,o⟩)
  have e := local_eq S T z
  simp only [c,show z ∈ add S T ↔ z ∈ T.pts by simp [add,o]] at e
  split
  · next p => rw [hits_subset T.ind (show add S T ⊆ T.pts from sdiff_subset) p]
  · next p =>
    rw [if_neg p] at e
    have l : hits G (add S T) z = 1 := by
      generalize hits G (add S T) z = t at e ⊢
      by_contra q
      rcases lt_or_gt_of_ne q with l|l <;> nlinarith
    omega

#print axioms gap
#print axioms variance
#print axioms perfect
end Shortcuts.Horizon.Trade
