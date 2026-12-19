import VeblenMain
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
def Geometry168 (C : Large G) :=
  ∀ x ∈ C.pts, ∀ y ∉ C.pts, y ∉ G.N x → Flat162 C (fan165 C x y)
noncomputable def failures168 (C : Large G) :=
  ∑ x ∈ C.pts, (2793 - (good167 C x).card)
variable (f : Exact153 C L)
include h f in
theorem tally168 : failures168 C + 2793 * L.card = 400 * 2793 := by
  have u (x : V) (m : x ∈ C.pts) :
      2793 - (good167 C x).card + (omit154 L x).card*49 = 2793 := by
    have le : (good167 C x).card ≤ ((univ \ C.pts) \ G.N x).card := card_le_card (filter_subset _ _)
    rw [base167 h m] at le
    have a := goodCount167 h f m
    omega
  have k := sum_congr rfl u
  rw [sum_add_distrib,←sum_mul,(moments159 h f).1,sum_const,smul_eq_mul,C.sz] at k
  unfold failures168
  omega

include h f in
theorem geometry168 : L.card = 400 ↔ Geometry168 C := by
  constructor
  · exact fun sz x m => (point167 h f m).mp (full154 h f sz m)
  intro g
  have eq := (moments159 h f).1
  rw [sum_congr rfl (fun x m => (point167 h f m).mpr (g x m)),sum_const,smul_eq_mul,C.sz] at eq
  omega

include h f in
theorem gap168 (n : ¬Geometry168 C) : 223440 ≤ failures168 C := by
  have a := degree159 h f
  have u := mt (geometry168 h f).mp n
  have r := tally168 h f
  omega
#print axioms tally168
#print axioms geometry168
#print axioms gap168

end Shortcuts.Horizon.Trade
