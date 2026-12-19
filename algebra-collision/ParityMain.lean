import SpreadsMain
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
def cost156 (n : ℕ) := n^2+48-14*n
include h s in
theorem total156 (no : ∀ y ∈ G.N x, mult97 L y ≠ 7) :
    (∑ y ∈ G.N x, cost156 (mult97 L y)) + 14*(L.card*8) =
      L.card*(L.card+7)+57*48 := by
  have a (y : V) (m : y ∈ G.N x) :
      cost156 (mult97 L y) + 14*mult97 L y = (mult97 L y)^2+48 := by
    have u := s.cap h m
    have n := no y m
    generalize mult97 L y = k at u n ⊢
    interval_cases k <;> norm_num [cost156] at n ⊢
  have b := sum_congr rfl a
  rw [sum_add_distrib,←mul_sum,s.mass h,sum_add_distrib,s.square98 h,sum_const,
    smul_eq_mul,h.deg] at b
  exact b

include h s in
theorem odd156 (ev : 2 ∣ L.card) (a : B ∈ L) :
    ∃ y ∈ block97 x B, ¬ 2 ∣ mult97 L y := by
  by_contra! bad
  have e : 2 ∣ ∑ y ∈ block97 x B, mult97 L y := dvd_sum bad
  rw [s.row h a] at e
  omega

include h s in
theorem force156 (sz : L.card = 48) : ∃ y ∈ G.N x, mult97 L y = 7 := by
  by_contra! no
  have a := total156 h s no
  rw [sz] at a
  obtain ⟨B,m⟩ := card_pos.mp (show 0 < L.card by omega)
  obtain ⟨y,p,n⟩ := odd156 h s (by omega) m
  have q := (mem_inter.mp p).1
  have k := single_le_sum (f := fun i => cost156 (mult97 L i)) (fun _ _ => Nat.zero_le _) q
  dsimp only at k
  have e : cost156 (mult97 L y) = 0 := by omega
  have u := s.cap h q
  have v := no y q
  generalize mult97 L y = r at e u v n
  interval_cases r <;> norm_num [cost156] at e v n

include h s in
theorem extend156 (lo : 48 ≤ L.card) :
    ∃ R : Finset (Large G), L ⊆ R ∧ Family97 C x R ∧ R.card = 57 := by
    by_cases hi : 49 ≤ L.card
    · exact extend148 h s hi
    obtain ⟨y,m,u⟩ := force156 h s (by omega)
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
    obtain ⟨R,a,b,c⟩ := extend148 h fam (by omega)
    exact ⟨R,(subset_insert _ _).trans a,b,c⟩
#print axioms force156
#print axioms extend156

end Shortcuts.Horizon.Trade
