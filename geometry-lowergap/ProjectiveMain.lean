import UniformMain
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
def omit154 (L : Finset (Large G)) (x : V) := L.filter fun B => x ∉ B.pts
variable (f : Exact153 C L)
include f in
omit [Fintype V] [Nonempty V] in
theorem family154 (m : x ∈ C.pts) : Family97 C x (omit154 L x) :=
  ⟨m,fun B b => f.adj B (mem_filter.mp b).1,fun _ b => (mem_filter.mp b).2⟩

include h f in
theorem full154 (sz : L.card = 400) (m : x ∈ C.pts) : (omit154 L x).card = 57 := by
  let P := omit154 L x
  have s := family154 f m
  have eq (y : V) (p : y ∈ G.N x) : mult97 P y = 8 := by
    rw [←uniform153 h f sz (C.ind.away m p)]
    unfold mult97 load80 P omit154
    rw [sum_boole,sum_boole,filter_filter]
    congr 2
    ext B
    simp only [mem_filter,add,mem_sdiff]
    have a := fun l => B.ind.away (a := x) l p
    have d := C.ind.away m p
    tauto
  have e := s.mass h
  rw [sum_congr rfl eq,sum_const,smul_eq_mul,h.deg] at e
  omega

include h f in
theorem plane154 (sz : L.card = 400) (m : x ∈ C.pts) (p : y ∈ G.N x) (q : z ∈ G.N x)
    (n : y ≠ z) : ∃! B, B ∈ L ∧ y ∈ add C B ∧ z ∈ add C B := by
  obtain ⟨B,⟨b,r,u⟩,k⟩ := plane101 h (family154 f m) (full154 h f sz m) p q n
  refine ⟨B,⟨(mem_filter.mp b).1,mem_sdiff.mpr ⟨r,C.ind.away m p⟩,
    mem_sdiff.mpr ⟨u,C.ind.away m q⟩⟩,?_⟩
  rintro D ⟨d,a,c⟩
  exact k D ⟨mem_filter.mpr ⟨d,D.ind.away (mem_sdiff.mp a).1 (G.sym p)⟩,
    (mem_sdiff.mp a).1,(mem_sdiff.mp c).1⟩

include h f in
theorem triple154 (sz : L.card = 400) (m : x ∈ C.pts) (a : u ∈ C.pts) (b : v ∈ C.pts)
    (i : x ≠ u) (j : x ≠ v)
    (noncol : ∀ z ∈ G.N x, z ∈ G.N u → z ∉ G.N v) :
    ∃! B, B ∈ L ∧ x ∉ B.pts ∧ u ∉ B.pts ∧ v ∉ B.pts := by
  obtain ⟨p,l,k⟩ := h.via i (fun e => C.ind.away m e a)
  obtain ⟨q,r,w⟩ := h.via j (fun e => C.ind.away m e b)
  obtain ⟨B,⟨d,g,e⟩,un⟩ := plane154 h f sz m l r (fun t => noncol p l k (t.symm ▸ w))
  refine ⟨B,⟨d,B.ind.away (mem_sdiff.mp g).1 (G.sym l),B.ind.away (mem_sdiff.mp g).1 (G.sym k),
    B.ind.away (mem_sdiff.mp e).1 (G.sym w)⟩,?_⟩
  rintro D ⟨dd,dx,du,dv⟩
  have step := (sym D C).trans (f.adj D dd)
  exact un D ⟨dd,forced81 h step (mem_sdiff.mpr ⟨m,dx⟩) (mem_sdiff.mpr ⟨a,du⟩) i l k,
    forced81 h step (mem_sdiff.mpr ⟨m,dx⟩) (mem_sdiff.mpr ⟨b,dv⟩) j r w⟩
#print axioms full154
#print axioms plane154
#print axioms triple154

end Shortcuts.Horizon.Trade
