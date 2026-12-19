import DualRoutesMain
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
include h in
theorem mixed173 (m : x ∈ C.pts) (o : y ∉ C.pts) :
    routes (dual170 F') x y = 1 := by
  have e : (dual170 F').N x ∩ (dual170 F').N y = G.N y ∩ add C (F'.plane x) := by
    rw [center170 F' m,outer170 F' o]
    ext i
    simp only [mem_inter,mem_union,mem_filter,mem_sdiff,add]
    tauto
  have k := perfect h (F'.tight x m) o
  rw [routes,e,center170 F' m,add_comm]
  simpa only [hits,add,mem_sdiff,o,not_false_eq_true,and_true] using k

include h in
theorem dualMoore173 : Moore (dual170 F') 57 := by
  refine ⟨regular171 h F',?_⟩
  intro x y n
  by_cases m : x ∈ C.pts
  · by_cases k : y ∈ C.pts
    · have o : y ∉ (dual170 F').N x := by
        rw [center170 F' m]
        exact fun a => (mem_sdiff.mp a).2 k
      have e : add C (F'.plane x) ∩ add C (F'.plane y) =
          pin (F'.plane x) C (F'.plane y) := by
        ext; simp only [add,pin,mem_sdiff,mem_inter];tauto
      rw [routes,if_neg o,zero_add,center170 F' m,center170 F' k,e]
      exact single84 h ((sym _ _).trans (F'.tight x m)) (F'.tight y k)
        (fun a => n (F'.inj m k a))
    exact mixed173 h F' m k
  by_cases k : y ∈ C.pts
  · have a := mixed173 h F' k m
    have e : y ∈ (dual170 F').N x ↔ x ∈ (dual170 F').N y :=
      ⟨fun i => (dual170 F').sym i,fun i => (dual170 F').sym i⟩
    rw [routes,inter_comm,if_congr e rfl rfl]
    exact a
  have eq : ((dual170 F').N x ∩ (dual170 F').N y) \ C.pts = (G.N x ∩ G.N y) \ C.pts := by
    ext i
    by_cases p : i ∈ C.pts
    · simp [p]
    simp only [mem_sdiff,mem_inter,retain170 F' m p,retain170 F' k p]
  have u := card_sdiff_add_card_inter ((dual170 F').N x ∩ (dual170 F').N y) C.pts
  rw [eq,common172 h F' m k n,card_sdiff_add_card_inter] at u
  rw [routes,←u,if_congr (retain170 F' m k) rfl rfl]
  exact h.unique x y n
#print axioms mixed173
#print axioms dualMoore173

end Shortcuts.Horizon.Trade
