import FansMain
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
include h in
theorem through166 (m : x ∈ C.pts) (o : y ∉ C.pts) (n : y ∉ G.N x) :
    Flat162 C (fan165 C x y) ↔
    ∃ B : Large G, dist C B = 57 ∧ x ∉ B.pts ∧ y ∈ B.pts := by
  constructor
  · intro p
    obtain ⟨B,⟨d,e⟩,_⟩ := build164 h p
    have i : x ∈ add B C := e.symm ▸ (show x ∈ fan165 C x y from mem_insert_self _ _)
    have j := (size165 h m o n).2.2
    rw [←e] at j
    exact ⟨B,d,(mem_sdiff.mp i).2,(mem_sdiff.mp ((contained161 h d o).mp j)).1⟩
  rintro ⟨B,d,i,j⟩
  have p := flat162 h d
  rw [span165 h p (mem_sdiff.mpr ⟨m,i⟩) o n ((contained161 h d o).mpr (mem_sdiff.mpr ⟨j,o⟩))]
  exact p

include h in
theorem fiber166 (m : x ∈ C.pts) (o : y ∉ C.pts) (n : y ∉ G.N x) :
    Flat162 C (fan165 C x y) ↔ (pool143 C x (shadow142 C x y)).card = 49 := by
  rw [through166 h m o n]
  have k : y ∈ pool143 C x (shadow142 C x y) := mem_filter.mpr ⟨mem_univ _,o,n,rfl⟩
  constructor
  · rintro ⟨B,d,i,j⟩
    have s : Family97 C x {B} := ⟨m,by simpa using d,by simpa using i⟩
    have b : B ∈ ({B} : Finset (Large G)) := mem_singleton_self _
    have l := pool155 h s b
    have a : y ∈ fib102 C x B := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨j,o⟩,n⟩
    rw [←l] at a
    rw [(mem_filter.mp a).2.2.2,l,size102 h s b]
  intro cnt
  obtain ⟨B,d,i,_,j⟩ := build146 (P := shadow142 C x y) h (empty165 m) (filter_subset _ _) (shadowSize142 h (empty165 m) o n) cnt
  rw [←j] at k
  exact ⟨B,d,i,(parts102 k).1⟩
#print axioms through166
#print axioms fiber166

end Shortcuts.Horizon.Trade
