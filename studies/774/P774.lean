import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S774
theorem parity (L : List Nat) :
    L.sum=(L.map (fun n => n%2)).sum+2*(L.map (fun n => n/2)).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons]; omega
theorem layers (s i j k t : Nat) (p : i ≤ 2*s) (q : j ≤ 2*s)
    (e : k+t ≤ 3248+i+j) : k+t ≤ 3248+4*s := by omega
#print axioms parity
#print axioms layers
end S774
