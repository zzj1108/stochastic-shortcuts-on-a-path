import Std
set_option maxHeartbeats 5000000
namespace Girth
variable {V R : Type}
inductive Vertex (V R : Type)
| old (v : V)
| parent (r : R)
| root
open Vertex
def expand (E : V → V → Prop) (b : V → R → Prop) : Vertex V R → Vertex V R → Prop
 | old x, old y => E x y
 | old x, parent r => b x r
 | parent r, old x => b x r
 | parent _, root => True
 | root, parent _ => True
 | _, _ => False
structure Sparse {W : Type} (E : W → W → Prop) : Prop where
  sym : ∀ x y, E x y → E y x
  irr : ∀ x, ¬E x x
  tri : ∀ x y z, E x y → E y z → E x z → False
  quad : ∀ x y z w, E x z → E z y → E x w → E w y → x=y ∨ z=w
structure Packing (E : V → V → Prop) (b : V → R → Prop) : Prop where
  func : ∀ x r s, b x r → b x s → r=s
  ind : ∀ x y r, b x r → b y r → E x y → False
  far : ∀ x y z r, b x r → b y r → E x z → E z y → x=y
variable {E : V → V → Prop} {b : V → R → Prop}
theorem restrict (g : Sparse (expand E b)) : Sparse E := by
  refine ⟨fun x y => g.sym (old x) (old y),fun x => g.irr (old x),
    fun x y z => g.tri (old x) (old y) (old z),?_⟩
  intro x y z w a c d e
  simpa using g.quad (old x) (old y) (old z) (old w) a c d e
theorem packing (g : Sparse (expand E b)) : Packing E b := by
  constructor
  · intro x r s a c
    simpa using g.quad (old x) root (parent r) (parent s) a trivial c trivial
  · intro x y r a c d
    exact g.tri (old x) (old y) (parent r) d c a
  · intro x y z r a c d e
    simpa using g.quad (old x) (old y) (old z) (parent r) d e a c
theorem construct (g : Sparse E) (p : Packing E b) : Sparse (expand E b) := by
  constructor
  · intro x y
    cases x <;> cases y <;> simp [expand]
    exact g.sym _ _
  · intro x
    cases x <;> simp [expand,g.irr]
  · intro x y z
    cases x <;> cases y <;> cases z <;> simp [expand]
    · exact g.tri _ _ _
    · exact fun a c d => p.ind _ _ _ d c a
    · exact p.ind _ _ _
    · exact fun a c d => p.ind _ _ _ a d c
  · intro x y z w
    cases x <;> cases y <;> cases z <;> cases w <;> simp [expand]
    · exact g.quad _ _ _ _
    · exact fun a c d e => p.far _ _ _ _ d e a c
    · exact p.far _ _ _ _
    · exact fun a _ d _ => Or.inr (p.func _ _ _ a d)
    · exact fun a c d e => p.far _ _ _ _ c e (g.sym _ _ a) d
    · exact p.func _ _ _
    · exact fun a c d e => p.far _ _ _ _ a d c (g.sym _ _ e)
    · exact fun a c _ _ => Or.inl (p.func _ _ _ a c)
    · exact p.func _ _ _
    · exact p.func _ _ _
    · exact p.func _ _ _
theorem rootCriterion : Sparse (expand E b) ↔ Sparse E ∧ Packing E b :=
  ⟨fun g => ⟨restrict g,packing g⟩,fun h => construct h.1 h.2⟩
#print axioms rootCriterion
-- A packing saturating a bounded compatibility relation is canonical.
open scoped Classical
noncomputable section
def cost (l : List V) (p : V → Prop) := (l.map (fun x => if p x then (1:Int) else 0)).sum
theorem cap (l : List V) (p q : V → Prop) (le : ∀ x, p x → q x) :
    cost l p ≤ cost l q ∧ (cost l p = cost l q → ∀ x ∈ l, q x → p x) := by
  induction l with
  | nil => simp [cost]
  | cons a l ih =>
    have h := le a
    have t := ih.1
    have v := ih.2
    simp only [cost,List.map_cons,List.sum_cons] at *
    by_cases u : p a
    · have w := h u
      simp only [if_pos w,if_pos u,List.mem_cons]
      refine ⟨by omega,?_⟩
      intro e x hx k
      rcases hx with rfl|r
      · exact u
      · exact v (by omega) x r k
    · by_cases w : q a
      · simp only [if_pos w,if_neg u]
        exact ⟨by omega,fun e => by omega⟩
      · simp only [if_neg w,if_neg u,List.mem_cons]
        refine ⟨by omega,?_⟩
        intro e x hx k
        rcases hx with rfl|r
        · contradiction
        · exact v (by omega) x r k
def Room (E ok : V → V → Prop) (x y : V) :=
  ok x y ∧ ¬ E x y ∧ (∀ z, E x z → E z y → x=y)
theorem exactFiber (l : List V) (all : ∀ x, x ∈ l)
    (ok : V → V → Prop) (g : Sparse (expand E b))
    (co : ∀ x y r, b x r → b y r → ok x y)
    (x : V) (r : R) (h : b x r)
    (size : cost l (fun y => b y r)=cost l (Room E ok x)) :
    ∀ y, b y r ↔ Room E ok x y := by
  have p := packing g
  have a : ∀ y, b y r → Room E ok x y := fun y t =>
    ⟨co _ _ _ h t,p.ind _ _ _ h t,fun z => p.far _ _ z _ h t⟩
  exact fun y => ⟨a y,(cap l _ _ a).2 size y (all y)⟩
#print axioms exactFiber
