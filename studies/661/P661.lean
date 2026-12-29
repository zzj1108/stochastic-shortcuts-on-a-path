import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S661
theorem distance (g w : Nat) (a : g ≤ w-1) (p : 1 ≤ w) : g+1 ≤ w := by omega
theorem visible (g k lost active : Nat)
    (total : g ≤ lost+active) (h : lost+1 ≤ k) :
    g+1-k ≤ active := by omega
theorem localMass (a b d v : Nat)
    (h : d ≤ a+b) (hv : a ≤ v) : d-v ≤ b := by omega
theorem foldBudget (xs : List Nat) (c : Nat)
    (h : ∀ x ∈ xs, c ≤ x) : xs.length * c ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih fun y hy => h y (by simp [hy])
    simp only [List.length_cons,List.sum_cons,Nat.add_mul,Nat.one_mul]
    omega
theorem product (g k l b active mass : Nat)
    (a : g+1-k ≤ active)
    (h : active * (g+1-l) ≤ mass)
    (j : mass + l ≤ 2*b) :
    (g+1-k)*(g+1-l) + l ≤ 2*b := by
  have e := Nat.mul_le_mul_right (g+1-l) a
  omega
theorem lowPair (k l b : Nat) (a : k ≤ 28) (c : l ≤ 28)
    (cap : b ≤ 449) (test : (58-k)*(58-l)+l ≤ 2*b) : False := by
  have t := Nat.mul_le_mul (show 30 ≤ 58-k by omega) (show 30 ≤ 58-l by omega)
  omega
#print axioms distance
#print axioms visible
#print axioms localMass
#print axioms foldBudget
#print axioms product
#print axioms lowPair
end S661
