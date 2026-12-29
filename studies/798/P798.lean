import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S798
def mass (L : List Int) := (L.map Int.natAbs).sum
def oddCount (L : List Int) := (L.map (fun i => i.natAbs%2)).sum
theorem losses (L : List Int) :
    L.sum.natAbs ≤ mass L ∧ mass L%2=L.sum.natAbs%2 ∧
    L.sum.natAbs%2 ≤ oddCount L ∧ oddCount L%2=L.sum.natAbs%2 := by
  induction L with
  | nil => decide
  | cons a L ih =>
    simp only [mass,oddCount,List.map_cons,List.sum_cons] at ih ⊢
    omega
theorem triple (A F C J D d m : Nat) (a : 3*A=D+2*C) (b : 3*F=m+2*J)
    (p : m%2=0) (q : A%2=F%2) (u : 2*d ≤ D+m) :
    2*d+2*C ≤ 3*A+m ∧ m+2*J=3*F ∧ F%2=0 ∧ A%2=0 := by omega
#print axioms losses
#print axioms triple
end S798
