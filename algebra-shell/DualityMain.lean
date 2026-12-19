import CertificatesMain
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
structure Frame169 (C : Large G) where
  plane : V → Large G
  tight : ∀ x ∈ C.pts, dist C (plane x) = 57
  inj : Set.InjOn plane ↑C.pts
variable (F' : Frame169 C)
omit [Fintype V] [Nonempty V] in
theorem index169 (f : Exact153 C L) (sz : L.card = 400) : Nonempty (Frame169 C) := by
  have k : Fintype.card C.pts = Fintype.card L := by simp [C.sz,sz]
  let e := Fintype.equivOfCardEq k
  let g := fun x => if m : x ∈ C.pts then (e ⟨x,m⟩).val else C
  have u (x : V) (m : x ∈ C.pts) : g x = (e ⟨x,m⟩).val := dif_pos m
  refine ⟨g,fun x m => by rw [u x m]; exact f.adj _ (e ⟨x,m⟩).property,?_⟩
  intro x m y n a
  rw [u x m,u y n] at a
  exact congrArg Subtype.val (e.injective (Subtype.ext a))

include h in
theorem exhaust169 (g : V → Large G) (tight : ∀ x ∈ C.pts, dist C (g x) = 57)
    (inj : Set.InjOn g ↑C.pts) :
    Exact153 C (C.pts.image g) ∧ (C.pts.image g).card = 400 := by
  have sz : (C.pts.image g).card = 400 := (card_image_of_injOn inj).trans C.sz
  have adj : ∀ B ∈ C.pts.image g, dist C B = 57 := by
    intro B b
    obtain ⟨x,m,rfl⟩ := mem_image.mp b
    exact tight x m
  refine ⟨⟨adj,?_⟩,sz⟩
  intro B d
  by_contra o
  have a : ∀ D ∈ insert B (C.pts.image g), dist C D = 57 := by
    intro D m
    rcases mem_insert.mp m with rfl|j
    · exact d
    exact adj D j
  have u := degree80 _ h a
  rw [card_insert_of_not_mem o,sz] at u
  omega

include h F' in
theorem ranks169 :
    (∀ x ∈ C.pts, (C.pts.filter fun i => x ∉ (F'.plane i).pts).card = 57) ∧
    (∀ y ∉ C.pts, (C.pts.filter fun i => y ∈ add C (F'.plane i)).card = 8) := by
  obtain ⟨f,sz⟩ := exhaust169 h F'.plane F'.tight F'.inj
  constructor
  · intro x m
    have a := full154 h f sz m
    unfold omit154 at a
    rw [filter_image,card_image_of_injOn (F'.inj.mono (by intro i b;exact (mem_filter.mp b).1))] at a
    exact a
  intro y o
  have a := uniform153 h f sz o
  unfold load80 at a
  rw [sum_boole,Nat.cast_id,filter_image,
    card_image_of_injOn (F'.inj.mono (by intro i b;exact (mem_filter.mp b).1))] at a
  exact a
#print axioms index169
#print axioms exhaust169
#print axioms ranks169

end Shortcuts.Horizon.Trade
