import CompletionMain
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
include h in
theorem gap124 (R : Finset (Large G)) (o : x ∉ B.pts) (cb : dist C B = 57)
    (xc : x ∈ C.pts) (sz : R.card = 6) (arms : ∀ A ∈ R, Arm107 C x B A) :
    Full115 C x B := by
  have co : C ∉ R := fun r => (arms C r).ne rfl
  have rr : Seven122 B x (insert C R) := by
    refine ⟨o,by rw [card_insert_of_not_mem co,sz],?_,?_⟩
    · intro A a
      rcases mem_insert.mp a with rfl|m
      · exact (sym B A).trans cb
      exact (arms A m).step
    intro A a
    rcases mem_insert.mp a with rfl|m
    · exact xc
    exact (arms A m).take
  obtain ⟨A,n,d,t'⟩ := complete123 h rr
  have ar : A ∉ R := fun a => n (mem_insert_of_mem a)
  refine ⟨insert A R,by rw [card_insert_of_not_mem ar,sz],?_⟩
  intro D m
  rcases mem_insert.mp m with rfl|a
  · exact ⟨d,fun e => n (mem_insert.mpr (Or.inl e.symm)),t'⟩
  exact arms D a

include h s t in
theorem budget124 (K : Finset (Large G)) (f : Large G → Finset (Large G)) (sub : K ⊆ L)
    (away : ∀ B ∈ K, C ∉ f B) (nextStep : ∀ B ∈ K, ∀ A ∈ f B, dist B A = 57) :
    1 + L.card + (K.biUnion f).card ≤ 343 + 2*(full119 C x L).card := by
  classical
  have bound (B : Large G) (m : B ∈ K) :
      (f B).card ≤ 5 + 2*(if B ∈ full119 C x L then 1 else 0) := by
    have v : ∀ Y ∈ insert C (f B), dist B Y = 57 := by
      intro Y a
      rcases mem_insert.mp a with rfl|z
      · exact (sym B Y).trans (s.tight B (sub m))
      exact nextStep B m Y z
    have u := edge96 h (s.tight B (sub m)) L _ s.tight v
    rw [card_insert_of_not_mem (away B m)] at u
    have r : ∀ A ∈ f B, Arm107 C x B A := fun A a => recover120 h s t (sub m)
      (nextStep B m A a) (fun e => away B m (e.symm ▸ a))
    by_cases n : 6 ≤ (f B).card
    · have l : Full115 C x B := by
        by_cases g : (f B).card = 6
        · exact gap124 h _ (s.out B (sub m)) (s.tight B (sub m)) s.mem g r
        exact ⟨f B,by omega,r⟩
      rw [if_pos (show B ∈ full119 C x L from mem_filter.mpr ⟨sub m,l⟩)]
      omega
    omega
  have a := sum_le_sum bound
  rw [sum_add_distrib,sum_const,smul_eq_mul,←mul_sum,sum_boole,Nat.cast_id] at a
  have u : (K.filter fun B => B ∈ full119 C x L) ⊆ full119 C x L := fun _ m => (mem_filter.mp m).2
  have z := card_le_card u
  have r := card_le_card sub
  have j : (K.biUnion f).card ≤ ∑ B ∈ K, (f B).card := card_biUnion_le
  omega
#print axioms gap124
#print axioms budget124

end Shortcuts.Horizon.Trade
