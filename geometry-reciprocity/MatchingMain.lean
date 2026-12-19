import TransversalMain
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

include h s in
theorem route106 (b : B ∈ L) (d : D ∈ L) (n : B ≠ D)
    (a : z ∈ fib102 C x B) (p : y ∈ G.N x) (q : y ∈ G.N z) :
    (∃ w, w ∈ fib102 C x D ∧ w ∈ G.N z) ↔ y ∉ D.pts := by
  have o := fun e => n (sep102 h s b d a e)
  have u := one104 h s d (parts102 a).2.1 o
  constructor
  · rintro ⟨w,m,r⟩ j
    have e := u.unique ⟨(mem_sdiff.mp m).1,r⟩ ⟨mem_sdiff.mpr ⟨j,C.ind.away s.mem p⟩,q⟩
    exact (parts102 m).2.2 (e.symm ▸ p)
  intro j
  obtain ⟨w,⟨m,r⟩,_⟩ := u
  have v := parent104 h a s.mem
  exact ⟨w,mem_sdiff.mpr ⟨m,fun l => j ((v.unique ⟨l,r⟩ ⟨p,q⟩) ▸ (mem_sdiff.mp m).1)⟩,r⟩
include h s in
theorem match106 (b : B ∈ L) (d : D ∈ L) (n : B ≠ D) (a : z ∈ fib102 C x B)
    (m : u ∈ fib102 C x D) (r : u ∈ G.N z) (l : v ∈ fib102 C x D) (k : v ∈ G.N z) : u = v :=
  (one104 h s d (parts102 a).2.1 (fun e => n (sep102 h s b d a e))).unique
    ⟨(mem_sdiff.mp m).1,r⟩ ⟨(mem_sdiff.mp l).1,k⟩
include h s t in
theorem count106 (b : B ∈ L) (a : z ∈ fib102 C x B) :
    (L.filter fun D => ∃ w, w ∈ fib102 C x D ∧ w ∈ G.N z).card = 48 := by
  obtain ⟨y,⟨p,q⟩,_⟩ := parent104 h a s.mem
  have eq : (L.filter fun D => ∃ w, w ∈ fib102 C x D ∧ w ∈ G.N z) =
      (L \ L.filter (fun D => y ∈ D.pts)).erase B := by
    ext D
    simp only [mem_filter,mem_erase,mem_sdiff]
    by_cases d : D ∈ L
    · by_cases e : B = D
      · subst D
        have j : ¬ ∃ w, w ∈ fib102 C x B ∧ w ∈ G.N z := by
          rintro ⟨w,m,r⟩
          exact B.ind.away (parts102 a).1 r (parts102 m).1
        simp [j]
      simp [d,route106 h s b d e a p q,Ne.symm e]
    simp [d]
  have r : B ∈ L \ L.filter (fun D => y ∈ D.pts) :=
    mem_sdiff.mpr ⟨b,fun m => B.ind.away (parts102 a).1 q (mem_filter.mp m).2⟩
  rw [eq,card_erase_of_mem r,card_sdiff (filter_subset _ _),t,pencil101 h s t p]
#print axioms route106
#print axioms match106
#print axioms count106

end Shortcuts.Horizon.Trade
