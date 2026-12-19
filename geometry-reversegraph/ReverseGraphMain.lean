import DualityMain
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
variable (F' : Frame169 C)
def row170 (F' : Frame169 C) (x : V) :=
  if x ∈ C.pts then add C (F'.plane x)
  else (G.N x \ C.pts) ∪ (C.pts.filter fun i => x ∈ add C (F'.plane i))

omit [Fintype V] [Nonempty V] in
theorem flip170 (a : y ∈ row170 F' x) : x ∈ row170 F' y := by
  unfold row170 at *
  by_cases m : x ∈ C.pts <;> by_cases n : y ∈ C.pts <;> simp [m,n,add] at a ⊢
  all_goals first | exact a | exact G.sym a

def dual170 (F' : Frame169 C) : Net V where
  N := row170 F'
  loop := by
    intro x
    by_cases m : x ∈ C.pts <;> simp [row170,m,add,G.loop]
  sym := flip170 F'

omit [Fintype V] [Nonempty V] in
theorem center170 (m : x ∈ C.pts) : (dual170 F').N x = add C (F'.plane x) :=
  if_pos m
omit [Fintype V] [Nonempty V] in
theorem outer170 (o : x ∉ C.pts) :
    (dual170 F').N x = (G.N x \ C.pts) ∪ (C.pts.filter fun i => x ∈ add C (F'.plane i)) :=
  if_neg o
omit [Fintype V] [Nonempty V] in
theorem retain170 (o : x ∉ C.pts) (p : y ∉ C.pts) :
    y ∈ (dual170 F').N x ↔ y ∈ G.N x := by
  simp [outer170 F' o,p]
omit [Fintype V] [Nonempty V] in
theorem independent170 : Independent (dual170 F') C.pts := by
  intro x m
  rw [center170 F' m]
  simp [add]
def base170 (F' : Frame169 C) : Large (dual170 F') := ⟨C.pts,independent170 F',C.sz⟩
#print axioms flip170
#print axioms retain170
#print axioms independent170

end Shortcuts.Horizon.Trade
