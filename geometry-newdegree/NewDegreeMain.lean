import LowerGapMain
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
variable (J' : Completion175 C)
def core179 (J' : Completion175 C) : Large J'.graph := ⟨C.pts,J'.ind,C.sz⟩

omit [Fintype V] [Nonempty V] in
theorem restore179 (F' : Frame169 C)
    (a : ∀ x ∈ C.pts, J'.graph.N x = add C (F'.plane x)) :
    dual170 F' = J'.graph := by
  have c (x : V) (m : x ∈ C.pts) : (dual170 F').N x = J'.graph.N x :=
    (center170 F' m).trans (a x m).symm
  have e : (dual170 F').N = J'.graph.N := by
    funext x
    by_cases m : x ∈ C.pts
    · exact c x m
    ext y
    by_cases n : y ∈ C.pts
    · have r : y ∈ (dual170 F').N x ↔ x ∈ (dual170 F').N y :=
        ⟨fun j => (dual170 F').sym j,fun j => (dual170 F').sym j⟩
      rw [r,c y n]
      exact ⟨fun j => J'.graph.sym j,fun j => J'.graph.sym j⟩
    exact (retain170 F' m n).trans (J'.keep x m y n).symm
  have extNet (A B : Net V) (r : A.N = B.N) : A = B := by
    cases A;cases B;congr
  exact extNet _ _ e

include h in
theorem reverse179 (n : signature177 J' ≠ rows177 C) :
    ∃ F' : Frame169 (core179 J'), dual170 F' = G := by
  let back : Completion175 (core179 J') := ⟨G,h,C.ind,fun x a y b => (J'.keep x a y b).symm⟩
  have k : signature177 back ≠ rows177 (core179 J') := Ne.symm n
  obtain ⟨F',a⟩ := (frame177 J'.moore back).resolve_left k
  exact ⟨F',restore179 back F' a⟩

include h in
theorem involution179 (F' : Frame169 C) :
    ∃ R : Frame169 (base170 F'), dual170 R = G := by
  let J : Completion175 C := ⟨dual170 F',dualMoore173 h F',independent170 F',
    fun _ o _ p => retain170 F' o p⟩
  apply reverse179 h J
  intro eq
  obtain ⟨x,m⟩ := card_pos.mp (show 0 < C.pts.card by rw [C.sz];decide)
  have a : J.graph.N x ∈ signature177 J := mem_image_of_mem _ m
  rw [eq] at a
  obtain ⟨y,n,e⟩ := mem_image.mp a
  exact (separate174 h (F'.plane x) n).1 (e.trans (center170 F' m))
#print axioms restore179
#print axioms reverse179
#print axioms involution179

end Shortcuts.Horizon.Trade
