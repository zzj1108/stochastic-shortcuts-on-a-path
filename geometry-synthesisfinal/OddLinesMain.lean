import RemainderMain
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
theorem force158 (sz : L.card = 46) : ∃ y ∈ G.N x, mult97 L y = 7 := by
  by_contra! no
  have a := total156 h s no
  rw [sz] at a
  let c := fun i => cost156 (mult97 L i)
  have row (B : Large G) (b : B ∈ L) :
      3 ≤ ∑ y ∈ G.N x, if y ∈ B.pts then c y else 0 := by
    obtain ⟨y,p,n⟩ := odd156 h s (by omega) b
    obtain ⟨q,j⟩ := mem_inter.mp p
    apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) q)
    rw [if_pos j]
    have u := s.cap h q
    have v := no y q
    unfold c
    generalize mult97 L y = r at u v n ⊢
    interval_cases r <;> norm_num [cost156] at v n ⊢
  have col (y : V) (m : y ∈ G.N x) :
      (∑ B ∈ L, if y ∈ B.pts then c y else 0) ≤ 5*c y := by
    have eq : (∑ B ∈ L, if y ∈ B.pts then c y else 0) = mult97 L y * c y := by
      rw [mult97,sum_mul]
      simp only [ite_mul,one_mul,zero_mul]
    rw [eq]
    have u := s.cap h m
    have v := no y m
    unfold c
    generalize mult97 L y = r at u v ⊢
    interval_cases r <;> norm_num [cost156] at v ⊢
  have i := sum_le_sum row
  rw [sum_const,smul_eq_mul,sz,sum_comm] at i
  have j := i.trans (sum_le_sum col)
  rw [←mul_sum] at j
  unfold c at j
  omega

include h s in
theorem extend158 (lo : 46 ≤ L.card) :
    ∃ R : Finset (Large G), L ⊆ R ∧ Family97 C x R ∧ R.card = 57 := by
    by_cases hi : 47 ≤ L.card
    · exact extend157 h s hi
    obtain ⟨y,m,u⟩ := force158 h s (by omega)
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
    obtain ⟨R,a,b,c⟩ := extend157 h fam (by omega)
    exact ⟨R,(subset_insert _ _).trans a,b,c⟩
#print axioms force158
#print axioms extend158

end Shortcuts.Horizon.Trade
