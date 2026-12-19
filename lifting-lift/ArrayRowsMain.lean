import WeavingMain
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
variable {P : Finset V}
include h s in
theorem frequency144 (sub : P ⊆ G.N x) (sz : P.card = 8)
    (cnt : (pool143 C x P).card = 49) (p : y ∈ P) (a : u ∈ cls103 C x y) :
    ((pool143 C x P).filter fun z => u ∈ G.N z).card = 7 := by
  let Q := pool143 C x P
  obtain ⟨j,m,n⟩ := exists_mem_ne (show 1 < P.card by omega) y
  have get (z : V) (l : z ∈ Q) : ∃ v ∈ cls103 C x j, v ∈ G.N z := (at143 h l m).exists
  choose! f g k using get
  have cap (i : V) (l : i ∈ cls103 C x y) :
      (Q.filter fun z => i ∈ G.N z).card ≤ 7 := by
    rw [←size103 h s (sub m)]
    apply card_le_card_of_injOn f (fun _ r => g _ (mem_filter.mp r).1)
    intro z r w t eq
    obtain ⟨zq,iz⟩ := mem_filter.mp r
    obtain ⟨wq,iw⟩ := mem_filter.mp t
    have d := data103 l
    have ne : i ≠ f z := fun e => n ((class103 h s d.2.2 d.1).unique
      ⟨sub m,e.symm ▸ g z zq⟩ ⟨sub p,l⟩)
    exact h.only ne (G.sym iz) (G.sym (k z zq)) (G.sym iw) (G.sym (eq.symm ▸ k w wq))
  have one (z : V) (l : z ∈ Q) : ((cls103 C x y).filter fun i => i ∈ G.N z).card = 1 := by
    obtain ⟨i,b,r⟩ := at143 h l p
    rw [eq_singleton_iff_unique_mem.mpr (show i ∈ ((cls103 C x y).filter fun i => i ∈ G.N z) ∧
      ∀ k ∈ ((cls103 C x y).filter fun i => i ∈ G.N z), k=i from
      ⟨mem_filter.mpr b,fun _ m => r _ (mem_filter.mp m)⟩),card_singleton]
  apply (sum_eq_sum_iff_of_le cap).mp _ u a
  rw [degreeSum131 (cls103 C x y) Q (fun i z => i ∈ G.N z),sum_congr rfl one,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,size103 h s (sub p),show Q.card = 49 from cnt]
#print axioms frequency144

end Shortcuts.Horizon.Trade
