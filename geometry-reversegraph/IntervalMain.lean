import DoubleLiftMain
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
theorem interval148 (lo : 49 ≤ L.card) (hi : L.card ≤ 56) :
    ∃ y ∈ G.N x, mult97 L y = 7 := by
  by_contra! o
  have a (y : V) (m : y ∈ G.N x) : 14*mult97 L y ≤ (mult97 L y)^2+48 := by
    have u := s.cap h m
    have n := o y m
    generalize mult97 L y = k at u n ⊢
    interval_cases k <;> norm_num at n ⊢
  have b := sum_le_sum a
  rw [←mul_sum,s.mass h,sum_add_distrib,s.square98 h,sum_const,smul_eq_mul,h.deg] at b
  generalize L.card = n at lo hi b
  interval_cases n <;> norm_num at b

include h s in
theorem extend148 (lo : 49 ≤ L.card) :
    ∃ R : Finset (Large G), L ⊆ R ∧ Family97 C x R ∧ R.card = 57 := by
  have top : L.card ≤ 57 := by
    have a := sum_le_sum (s := G.N x) fun y m => s.cap h m
    rw [s.mass h,sum_const,smul_eq_mul,h.deg] at a
    omega
  suffices rec' : ∀ n : ℕ, ∀ T : Finset (Large G), Family97 C x T → 49 ≤ T.card →
      T.card+n=57 → ∃ R : Finset (Large G), T ⊆ R ∧ Family97 C x R ∧ R.card = 57 by
    exact rec' (57-L.card) L s lo (by omega)
  intro n
  induction n with
  | zero =>
    intro T r _ z
    exact ⟨T,Subset.refl _,r,by omega⟩
  | succ n ih =>
    intro T r l z
    obtain ⟨y,m,u⟩ := interval148 h r l (by omega)
    obtain ⟨B,o,d,p,_⟩ := lift146 h r m u
    have fam : Family97 C x (insert B T) := by
      refine ⟨r.mem,?_,?_⟩
      · intro A a
        rcases mem_insert.mp a with rfl|i
        · exact d
        exact r.tight A i
      intro A a
      rcases mem_insert.mp a with rfl|i
      · exact p
      exact r.out A i
    have cnt := card_insert_of_not_mem o
    obtain ⟨R,a,b,c⟩ := ih _ fam (by omega) (by omega)
    exact ⟨R,(subset_insert _ _).trans a,b,c⟩

include h s in
theorem dichotomy148 (closed : ∀ B, dist C B = 57 → B ∈ L) :
    L.card ≤ 48 ∨ L.card = 57 := by
  by_cases lo : 49 ≤ L.card
  · obtain ⟨R,a,b,c⟩ := extend148 h s lo
    have eq : R = L := Subset.antisymm (fun B m => closed _ (b.tight B m)) a
    exact .inr (eq ▸ c)
  exact .inl (by omega)
#print axioms interval148
#print axioms extend148
#print axioms dichotomy148

end Shortcuts.Horizon.Trade
