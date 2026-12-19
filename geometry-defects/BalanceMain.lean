import FinalBoundMain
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
def quota121 (B : Large G) (x z : V) : ℕ :=
  7*(if z ∈ B.pts ∧ z ∉ G.N x then 1 else 0) + hits G (block97 x B) z

omit [Fintype V] [Nonempty V] in
theorem split121 (B : Large G) (x z : V) :
    quota121 B x z + 7*(if z ∈ block97 x B then 1 else 0) =
    7*(if z ∈ B.pts then 1 else 0) + hits G (block97 x B) z := by
  unfold quota121
  by_cases a : z ∈ B.pts <;> by_cases c : z ∈ G.N x <;> simp [block97,a,c]
  all_goals omega

include h in
theorem balance121 (o : x ∉ B.pts) (z : V) :
    (∑ y ∈ G.N z, quota121 B x y) + 8*quota121 B x z = 64 := by
  have a := sum_congr (s₁ := G.N z) rfl (fun y _ => split121 B x y)
  have f (P : Finset V) : (G.N z).filter (fun y => y ∈ P) = G.N z ∩ P := by ext; simp
  simp only [sum_add_distrib,←mul_sum,sum_boole,Nat.cast_id,f] at a
  have c := h.hits_row (block97 x B) z
  rw [show (block97 x B).card = 8 from h.coclique400 B.ind B.sz x o] at c
  have l := split121 B x z
  have r := row99 h B z
  unfold hits at c l
  unfold hits at a
  split_ifs at c l r <;> omega

include h in
theorem mass121 (o : x ∉ B.pts) : ∑ z : V, quota121 B x z = 3200 := by
  have a := sum_congr (s₁ := univ) rfl (fun z _ => split121 B x z)
  simp only [sum_add_distrib,←mul_sum,sum_boole,Nat.cast_id,h.hits_first,filter_mem_eq_inter,
    univ_inter,B.sz,show (block97 x B).card = 8 from h.coclique400 B.ind B.sz x o] at a
  omega
#print axioms balance121
#print axioms mass121

end Shortcuts.Horizon.Trade
