import BranchMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
variable {L : Finset (Large G)}
theorem Family97.square98 (h : Moore G 57) (s : Family97 C x L) :
    ∑ y ∈ G.N x, (mult97 L y)^2 = L.card*(L.card+7) := by
  have a (y : V) (_ : y ∈ G.N x) : (mult97 L y)^2 =
      ∑ B ∈ L, if y ∈ B.pts then mult97 L y else 0 := by
    rw [pow_two]
    conv => lhs; rhs; unfold mult97
    simp only [mul_sum,mul_ite,mul_one,mul_zero]
  have b (B : Large G) (p : B ∈ L) :
      (∑ y ∈ G.N x, if y ∈ B.pts then mult97 L y else 0) = L.card+7 := by
    have eq : (G.N x).filter (fun y => y ∈ B.pts) = block97 x B := by ext; simp [block97]
    rw [←sum_filter,eq]
    exact s.row h p
  rw [sum_congr rfl a,sum_comm,sum_congr rfl b,sum_const,smul_eq_mul]

theorem Family97.range98 (h : Moore G 57) (s : Family97 C x L)
    (t : L.card=56) (p : y ∈ G.N x) : mult97 L y = 7 ∨ mult97 L y = 8 := by
  have a (i : V) (_ : i ∈ G.N x) : 15*mult97 L i ≤ (mult97 L i)^2+56 := by
    by_cases v : mult97 L i ≤ 7 <;> nlinarith
  have e : (∑ i ∈ G.N x, 15*mult97 L i) = ∑ i ∈ G.N x, ((mult97 L i)^2+56) := by
    rw [←mul_sum,s.mass h,sum_add_distrib,s.square98 h,sum_const,smul_eq_mul,h.deg,t]
    decide
  have l := (sum_eq_sum_iff_of_le a).mp e y p
  have q := s.cap h p
  generalize mult97 L y = k at l q ⊢
  interval_cases k <;> norm_num at l ⊢

def hole98 (x : V) (L : Finset (Large G)) := (G.N x).filter (fun y => mult97 L y=7)

theorem Family97.missing98 (h : Moore G 57) (s : Family97 C x L) (t : L.card=56) :
    (hole98 x L).card=8 ∧ ∀ B ∈ L, (block97 x B ∩ hole98 x L).card=1 := by
  have eq (P : Finset V) (sub : P ⊆ G.N x) :
      (∑ y ∈ P, mult97 L y) + (P ∩ hole98 x L).card = P.card*8 := by
    have a (y : V) (p : y ∈ P) :
        mult97 L y + (if y ∈ hole98 x L then 1 else 0)=8 := by
      rcases s.range98 h t (sub p) with e|e <;> simp [hole98,sub p,e]
    have l := sum_congr rfl a
    rw [sum_add_distrib,sum_boole,Nat.cast_id,sum_const,smul_eq_mul] at l
    simpa only [show P.filter (fun y => y ∈ hole98 x L)=P ∩ hole98 x L by ext; simp] using l
  constructor
  · have b := eq (G.N x) (Subset.refl _)
    rw [inter_eq_right.mpr (show hole98 x L ⊆ G.N x from filter_subset _ _),s.mass h,h.deg,t] at b
    omega
  intro B p
  have l := eq (block97 x B) inter_subset_left
  rw [s.row h p,t,show (block97 x B).card=8 from h.coclique400 B.ind B.sz x (s.out B p)] at l
  omega
#print axioms Family97.square98
#print axioms Family97.range98
#print axioms Family97.missing98
end Shortcuts.Horizon.Trade
