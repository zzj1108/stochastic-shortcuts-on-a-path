import BoundaryMain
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
variable (J' K' : Completion175 C)
include h in
theorem all178 (n : signature177 J' ≠ rows177 C) (R : Finset V) :
    R ∈ signature177 J' ↔ ∃ B : Large G, dist C B = 57 ∧ R = add C B := by
  obtain ⟨F',a⟩ := (frame177 h J').resolve_left n
  constructor
  · intro i
    obtain ⟨x,m,rfl⟩ := mem_image.mp i
    exact ⟨F'.plane x,F'.tight x m,a x m⟩
  rintro ⟨B,d,rfl⟩
  obtain ⟨x,m,rfl⟩ := mem_image.mp ((exhaust169 h _ F'.tight F'.inj).1.all B d)
  exact mem_image.mpr ⟨x,m,a x m⟩

include h in
theorem unique178 (n : signature177 J' ≠ rows177 C) (k : signature177 K' ≠ rows177 C) :
    signature177 J' = signature177 K' := by
  ext R
  rw [all178 h J' n,all178 h K' k]

include h in
theorem criterion178 (f : Exact153 C L) :
    L.card = 400 ↔ ∃ J' : Completion175 C, signature177 J' ≠ rows177 C := by
  constructor
  · intro sz
    obtain ⟨F'⟩ := index169 f sz
    let J' : Completion175 C := ⟨dual170 F',dualMoore173 h F',independent170 F',
      fun _ o _ p => retain170 F' o p⟩
    refine ⟨J',?_⟩
    intro eq
    obtain ⟨x,m⟩ := card_pos.mp (show 0 < C.pts.card by rw [C.sz];decide)
    have a : J'.graph.N x ∈ signature177 J' := mem_image_of_mem _ m
    rw [eq] at a
    obtain ⟨y,n,e⟩ := mem_image.mp a
    exact (separate174 h (F'.plane x) n).1 (e.trans (center170 F' m))
  rintro ⟨J',n⟩
  obtain ⟨F',_⟩ := (frame177 h J').resolve_left n
  obtain ⟨g,sz⟩ := exhaust169 h _ F'.tight F'.inj
  have eq : L = C.pts.image F'.plane := Subset.antisymm
    (fun B a => g.all B (f.adj B a)) (fun B a => f.all B (g.adj B a))
  exact eq.symm ▸ sz
#print axioms all178
#print axioms unique178
#print axioms criterion178

end Shortcuts.Horizon.Trade
