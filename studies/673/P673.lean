import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S673
theorem parity (a h : Int) (ratio : h=3136-2*a)
    (bad : h%4=2) : a%2=1 := by omega
theorem oddValency (xs : List Int)
    (h : ∀ x ∈ xs, x%2=1) :
    xs.sum%2=(xs.length:Int)%2 := by
  induction xs with
  | nil => simp
  | cons x t ih =>
    have e := h x (by simp)
    have f := ih (fun y a => h y (by simp [a]))
    simp only [List.sum_cons,List.length_cons]
    omega
theorem localObstruction (xs : List Int) (len : xs.length=57)
    (pairs : xs.sum%2=0) (h : ∀ x ∈ xs, x%2=1) : False := by
  have e := oddValency xs h
  omega
theorem excess (x : Nat) :
    2850*(1065+x) < (2112+x)*(1662+x) := by
  simp only [Nat.mul_add,Nat.add_mul]
  omega
theorem exclusion (s t b : Nat) (a : s ≤ b) (c : b ≤ 1065)
    (p : t ≤ s+73)
    (flow : (3250-t)*(2800-t) ≤ 2850*(2*b-s)) : False := by
  have l := Nat.mul_le_mul (show 2112+(1065-s) ≤ 3250-t by omega)
    (show 1662+(1065-s) ≤ 2800-t by omega)
  have m := excess (1065-s)
  omega
#print axioms parity
#print axioms oddValency
#print axioms localObstruction
#print axioms excess
#print axioms exclusion
end S673
