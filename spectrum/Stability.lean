import FiniteChecks
set_option autoImplicit false
namespace Shortcuts
variable {V : Type} {A : V → V → Prop}

theorem ExactMetric.triangle {d : V → V → Nat} (h : ExactMetric A d) (x u y : V) :
    d x y ≤ d x u + d u y := h.lower ((h.attain x u).join (h.attain u y))

private theorem simulateInsert {m d : V → V → Nat} (hm : ExactMetric A m)
    (a b : V) (oldLoss move : Nat) (old : ∀ x y, m x y ≤ d x y+oldLoss)
    (ab : m a b ≤ 1+move) (ba : m b a ≤ 1+move) (x y : V) :
    m x y ≤ relax d a b x y + 2*oldLoss+move := by
  have direct := old x y
  have left := old x a
  have right := old b y
  have left' := old x b
  have right' := old a y
  have p₁ := hm.triangle x a y
  have p₂ := hm.triangle a b y
  have p₃ := hm.triangle x b y
  have p₄ := hm.triangle b a y
  unfold relax
  omega

def moveCost {n : Nat} (e q : Chord n) :=
  pathDist e.1 q.1 + pathDist e.2 q.2

private theorem distanceToMovedEdge {n : Nat} (e q : Chord n) :
    let d := relax pathDist q.1 q.2
    d e.1 e.2 ≤ 1+moveCost e q ∧ d e.2 e.1 ≤ 1+moveCost e q := by
  dsimp only
  unfold relax moveCost pathDist
  omega

theorem compareSingle {n : Nat} (e q : Chord n) (x y : Fin n) :
    relax pathDist q.1 q.2 x y ≤ relax pathDist e.1 e.2 x y + moveCost e q := by
  have ref := insertExact (pathExact n) q.1 q.2
  have costs := distanceToMovedEdge e q
  have cheap : ∀ i j : Fin n, relax pathDist q.1 q.2 i j ≤ pathDist i j+0 := by
    intro i j; unfold relax; omega
  simpa using simulateInsert ref e.1 e.2 0 (moveCost e q) cheap costs.1 costs.2 x y

theorem compareTwo {n : Nat} (e f q : Chord n) (x y : Fin n) :
    let dq := relax pathDist q.1 q.2
    let d₂ := relax (relax pathDist e.1 e.2) f.1 f.2
    dq x y ≤ d₂ x y + (2*moveCost e q + moveCost f q) ∧
    d₂ x y ≤ dq x y + moveCost e q := by
  dsimp only
  have ref := insertExact (pathExact n) q.1 q.2
  have costs := distanceToMovedEdge f q
  constructor
  · have h := simulateInsert ref f.1 f.2 (moveCost e q) (moveCost f q)
      (compareSingle e q) costs.1 costs.2 x y
    omega
  · have h := compareSingle q e x y
    have c : moveCost e q = moveCost q e := by unfold moveCost pathDist; omega
    have cheap : relax (relax pathDist e.1 e.2) f.1 f.2 x y ≤ relax pathDist e.1 e.2 x y :=
      Nat.min_le_left _ _
    omega

private theorem sumShift {U : Type} (l : List U) (f g : U → Nat) (K : Nat)
    (h : ∀ x, f x ≤ g x + K) :
    (l.map f).sum ≤ (l.map g).sum + l.length*K := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

private theorem finShift {n : Nat} (d t : Fin n → Nat) (K : Nat) (h : ∀ x, d x ≤ t x+K) :
    ((List.finRange n).map d).sum ≤ ((List.finRange n).map t).sum + n*K := by
  simpa using sumShift (List.finRange n) d t K h

theorem totalShift {n : Nat} (d t : Fin n → Fin n → Nat) (K : Nat)
    (h : ∀ x y, d x y ≤ t x y+K) : total d ≤ total t + n*(n*K) := by
  unfold total
  apply finShift
  intro x
  apply finShift
  intro y
  by_cases hxy : x < y <;> simp [hxy,h]

-- Uniform Wiener-sum perturbation bounds. The paper only needs absolute constants.
theorem totalStability {n : Nat} (e f q : Chord n) :
    let dq := relax pathDist q.1 q.2
    let d₂ := relax (relax pathDist e.1 e.2) f.1 f.2
    total dq ≤ total d₂ + n*(n*(2*moveCost e q + moveCost f q)) ∧
    total d₂ ≤ total dq + n*(n*moveCost e q) := by
  constructor
  · exact totalShift _ _ _ (fun x y => (compareTwo e f q x y).1)
  · exact totalShift _ _ _ (fun x y => (compareTwo e f q x y).2)

#print axioms totalStability
end Shortcuts
