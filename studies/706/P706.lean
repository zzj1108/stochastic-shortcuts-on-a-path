import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S706
theorem row (w g r a i c : Nat) (w0 : w ≤ g)
    (h : i+c=g+r) (q : i+a=w) : c=g-w+r+a := by omega
theorem add (xs : List Nat) (b : Nat) :
    (xs.map (fun x => b+x)).sum = xs.length*b+xs.sum := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.map_cons,List.sum_cons,List.length_cons,
      Nat.succ_mul,ih]; omega
theorem coincide (g w s d : Nat) (h : 2*s+2*w < 3*g)
    (u : 2*(g-w)+d ≤ 2*s) (p : d=0 ∨ g ≤ d) : d=0 := by omega
#print axioms row
#print axioms add
#print axioms coincide
end S706
