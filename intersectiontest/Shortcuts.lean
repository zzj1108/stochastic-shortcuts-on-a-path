import Std

set_option autoImplicit false
namespace Shortcuts

/- Vertices are actual stations. A walk has exactly the indicated number of edges. -/
inductive Walk {V : Type} (A : V → V → Prop) : V → V → Nat → Prop where
  | nil (x : V) : Walk A x x 0
  | cons {x z y : V} {k : Nat} : A x z → Walk A z y k → Walk A x y (1 + k)

variable {V : Type} {A B : V → V → Prop}

theorem Walk.mapEdges {x y : V} {k : Nat} (h : Walk A x y k)
    (inc : ∀ x y, A x y → B x y) : Walk B x y k := by
  induction h with
  | nil => exact .nil _
  | cons edge _ ih => exact .cons (inc _ _ edge) ih

theorem Walk.join {x y z : V} {j k : Nat} (h : Walk A x y j)
    (g : Walk A y z k) : Walk A x z (j+k) := by
  induction h with
  | nil => simpa using g
  | cons edge _ ih => simpa only [Nat.add_assoc] using Walk.cons edge (ih g)

structure ExactMetric {V : Type} (A : V → V → Prop) (d : V → V → Nat) : Prop where
  self : ∀ x, d x x = 0
  step : ∀ x z, A x z → ∀ y, d x y ≤ 1 + d z y
  attain : ∀ x y, Walk A x y (d x y)

theorem ExactMetric.lower {d : V → V → Nat} (h : ExactMetric A d)
    {x y : V} {k : Nat} (w : Walk A x y k) : d x y ≤ k := by
  induction w with
  | nil x => simp [h.self]
  | cons edge _ ih => exact Nat.le_trans (h.step _ _ edge _) (Nat.add_le_add_left ih 1)

theorem ExactMetric.shortest {d : V → V → Nat} (h : ExactMetric A d) (x y : V) :
    Walk A x y (d x y) ∧ ∀ k, Walk A x y k → d x y ≤ k :=
  ⟨h.attain x y, fun _ w => h.lower w⟩

def PathAdj {n : Nat} (x y : Fin n) : Prop := x.val+1=y.val ∨ y.val+1=x.val
def pathDist {n : Nat} (x y : Fin n) : Nat := (x.val-y.val)+(y.val-x.val)

theorem pathAttains {n : Nat} (x y : Fin n) : Walk PathAdj x y (pathDist x y) := by
  by_cases heq : x.val=y.val
  · have eq : x=y := Fin.ext heq
    subst y
    simpa [pathDist] using (Walk.nil (A := PathAdj) x)
  · by_cases hlt : x.val<y.val
    · let z : Fin n := ⟨x.val+1, by have := y.isLt; omega⟩
      have edge : PathAdj x z := Or.inl rfl
      have drop : pathDist x y = 1 + pathDist z y := by simp [pathDist,z]; omega
      rw [drop]
      exact .cons edge (pathAttains z y)
    · let z : Fin n := ⟨x.val-1, by have := x.isLt; omega⟩
      have edge : PathAdj x z := Or.inr (by dsimp [z]; omega)
      have drop : pathDist x y = 1 + pathDist z y := by simp [pathDist,z]; omega
      rw [drop]
      exact .cons edge (pathAttains z y)
termination_by pathDist x y
decreasing_by all_goals simp_all [pathDist,z] <;> omega

theorem pathExact (n : Nat) : ExactMetric (@PathAdj n) pathDist where
  self x := by simp [pathDist]
  step x z e y := by rcases e with h|h <;> unfold pathDist <;> omega
  attain := pathAttains

abbrev Chord (n : Nat) := Fin n × Fin n

def addEdge (A : V → V → Prop) (a b : V) (x z : V) : Prop :=
  A x z ∨ (x=a ∧ z=b) ∨ (x=b ∧ z=a)

def relax (d : V → V → Nat) (a b x y : V) : Nat :=
  min (d x y) (min (d x a + 1 + d b y) (d x b + 1 + d a y))

theorem insertExact {d : V → V → Nat} (h : ExactMetric A d) (a b : V) :
    ExactMetric (addEdge A a b) (relax d a b) := by
  have keep : ∀ x y, A x y → addEdge A a b x y := fun _ _ e => Or.inl e
  constructor
  · intro x; simp [relax,h.self]
  · intro x z edge y
    rcases edge with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have := h.step x z e y
      have := h.step x z e a
      have := h.step x z e b
      unfold relax
      omega
    · simp only [relax,h.self,Nat.zero_add]; omega
    · simp only [relax,h.self,Nat.zero_add]; omega
  · intro x y
    have direct := (h.attain x y).mapEdges keep
    have forward : Walk (addEdge A a b) x y (d x a+1+d b y) := by
      have edge : addEdge A a b a b := Or.inr (Or.inl ⟨rfl,rfl⟩)
      simpa only [Nat.add_assoc] using
        (((h.attain x a).mapEdges keep).join (.cons edge ((h.attain b y).mapEdges keep)))
    have backward : Walk (addEdge A a b) x y (d x b+1+d a y) := by
      have edge : addEdge A a b b a := Or.inr (Or.inr ⟨rfl,rfl⟩)
      simpa only [Nat.add_assoc] using
        (((h.attain x b).mapEdges keep).join (.cons edge ((h.attain a y).mapEdges keep)))
    unfold relax
    simp only [Nat.min_def]
    split <;> first | assumption | split <;> assumption

theorem twoChordShortest {n : Nat} (e f : Chord n) (x y : Fin n) :
    let A := addEdge (addEdge PathAdj e.1 e.2) f.1 f.2
    let k := relax (relax pathDist e.1 e.2) f.1 f.2 x y
    Walk A x y k ∧ ∀ j, Walk A x y j → k ≤ j :=
  ((insertExact (insertExact (pathExact n) e.1 e.2) f.1 f.2)).shortest x y

#print axioms twoChordShortest
end Shortcuts
