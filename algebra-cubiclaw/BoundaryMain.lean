import DefectsMain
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
def rows177 (C : Large G) := C.pts.image G.N
def signature177 (J' : Completion175 C) := C.pts.image J'.graph.N
variable (J' : Completion175 C)
include h in
omit [Fintype V] [Nonempty V] in
theorem card177 (C : Large G) : (rows177 C).card = 400 := by
  let j : Completion175 C := ⟨G,h,C.ind,by intros; rfl⟩
  exact (card_image_of_injOn (inj176 j)).trans C.sz

include h in
theorem frame177 : signature177 J' = rows177 C ∨
    ∃ F' : Frame169 C, ∀ x ∈ C.pts, J'.graph.N x = add C (F'.plane x) := by
  rcases pure176 h J' with p|p
  · left
    apply eq_of_subset_of_card_le
    · intro R a
      obtain ⟨x,m,rfl⟩ := mem_image.mp a
      obtain ⟨y,n,e⟩ := p x m
      exact mem_image.mpr ⟨y,n,e.symm⟩
    rw [card177 h C,signature177,card_image_of_injOn (inj176 J'),C.sz]
  right
  letI : Nonempty (Large G) := ⟨C⟩
  choose! f d e using p
  have inj : Set.InjOn f ↑C.pts := by
    intro x m y n a
    apply inj176 J' m n
    rw [e x m,e y n,a]
  exact ⟨⟨f,d,inj⟩,e⟩

include h in
theorem disjoint177 (ne : signature177 J' ≠ rows177 C) :
    Disjoint (signature177 J') (rows177 C) := by
  obtain ⟨F',a⟩ := (frame177 h J').resolve_left ne
  apply disjoint_left.mpr
  intro R i j
  obtain ⟨x,m,rfl⟩ := mem_image.mp i
  obtain ⟨y,n,e⟩ := mem_image.mp j
  exact (separate174 h (F'.plane x) n).1 (e.trans (a x m))
#print axioms card177
#print axioms frame177
#print axioms disjoint177

end Shortcuts.Horizon.Trade
