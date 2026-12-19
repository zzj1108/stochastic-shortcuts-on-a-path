import ParityMain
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
include h s in
theorem force157 (sz : L.card = 47) : ∃ y ∈ G.N x, mult97 L y = 7 := by
  by_contra! no
  have a := total156 h s no
  rw [sz] at a
  have repr (y : V) (m : y ∈ G.N x) :
      cost156 (mult97 L y) = 3*(if mult97 L y = 5 then 1 else 0) +
        8*(if mult97 L y = 4 then 1 else 0) := by
    have k := single_le_sum (f := fun i => cost156 (mult97 L i)) (fun _ _ => Nat.zero_le _) m
    dsimp only at k
    have e : cost156 (mult97 L y) ≤ 10 := by omega
    have u := s.cap h m
    have v := no y m
    generalize mult97 L y = r at e u v ⊢
    interval_cases r <;> norm_num [cost156] at e v ⊢
  rw [sum_congr rfl repr,sum_add_distrib,←mul_sum,←mul_sum] at a
  omega

include h s in
theorem extend157 (lo : 47 ≤ L.card) :
    ∃ R : Finset (Large G), L ⊆ R ∧ Family97 C x R ∧ R.card = 57 := by
    by_cases hi : 48 ≤ L.card
    · exact extend156 h s hi
    obtain ⟨y,m,u⟩ := force157 h s (by omega)
    obtain ⟨B,o,d,p,_⟩ := lift146 h s m u
    have fam : Family97 C x (insert B L) := by
      refine ⟨s.mem,?_,?_⟩
      · intro A a
        rcases mem_insert.mp a with rfl|i
        · exact d
        exact s.tight A i
      intro A a
      rcases mem_insert.mp a with rfl|i
      · exact p
      exact s.out A i
    have cnt := card_insert_of_not_mem o
    obtain ⟨R,a,b,c⟩ := extend156 h fam (by omega)
    exact ⟨R,(subset_insert _ _).trans a,b,c⟩
#print axioms force157
#print axioms extend157

end Shortcuts.Horizon.Trade
