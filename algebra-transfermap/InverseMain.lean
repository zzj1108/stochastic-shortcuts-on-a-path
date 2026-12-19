import ConcurrenceMain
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
def Full115 (C : Large G) (x : V) (B : Large G) :=
  ∃ R : Finset (Large G), R.card = 7 ∧ ∀ A ∈ R, Arm107 C x B A
include h s t b in
theorem realize115 (f : Full115 C x B) (yp : y ∈ block97 x B) (pp : p ∈ block97 x B)
    (n : y ≠ p) : ∃ A, Dir111 C x L B A p y := by
  obtain ⟨R,sz,arms⟩ := f
  have o : C ∉ R := fun m => (arms C m).ne rfl
  have eq : (insert C R).card = 8 := by rw [card_insert_of_not_mem o,sz]
  obtain ⟨u,uc,perm,_,col⟩ := latin110 h s t b _ eq (mem_insert_self _ _)
    (fun A a r => arms A ((mem_insert.mp a).resolve_left r))
  have m := pp
  rw [← col y yp] at m
  obtain ⟨A,a,l⟩ := mem_image.mp m
  change u A y = p at l
  have ne : A ≠ C := by
    intro r
    subst A
    rw [uc] at l
    exact n l
  exact ⟨A,b,arms A ((mem_insert.mp a).resolve_left ne),pp,yp,l ▸ perm A a ne y yp⟩
include h s t in
theorem inverse115 (d : Dir111 C x L B A p y) (qp : q ∈ block97 x B) :
    ∃ j, Dir111 C x L B A q j := by
  obtain ⟨f,perm,eq,_⟩ := derange110 h s t d.base d.arm
  have m := qp
  rw [← eq] at m
  obtain ⟨j,a,l⟩ := mem_image.mp m
  exact ⟨j,d.base,d.arm,qp,a,l ▸ perm j a⟩
include h s t in
theorem swap115 (d : Dir111 C x L B A p y) (e : Dir111 C x L B F q j)
    (a : Dir111 C x L B A r v) (c : Dir111 C x L B F r v) : A = F := by
  obtain ⟨f,pf,_⟩ := derange110 h s t d.base d.arm
  obtain ⟨k,pk,_⟩ := derange110 h s t e.base e.arm
  have l := (law110 h s t d.base d.arm a.atY a.atY (pf v a.atY) a.code).mp rfl
  have m := (law110 h s t e.base e.arm c.atY c.atY (pk v c.atY) c.code).mp rfl
  by_contra n
  exact separate110 h s t d.base d.arm e.arm n pf pk a.atY (l.trans m.symm)
#print axioms realize115
#print axioms inverse115
#print axioms swap115

end Shortcuts.Horizon.Trade
