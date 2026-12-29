import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S683
inductive Packet (r : Nat) : Prop where
  | full (z : Nat) (a : r+4*z=3250) (b : 31418*z ≤ 14355250)
  | one (m : Nat) (a : m+r=3250) (b : 40043584*m ≤ 65646672000)
  | three (m : Nat) (a : m+r=3250) (b : 30206016*m ≤ 57015504000)
  | seven (m k : Nat) (a : m+3*k+r=3250)
      (b : 1653796*m+4964178*k ≤ 3346622500)
theorem rankFloor (r : Nat) (h : Packet r) : 1227 ≤ r := by
  cases h <;> omega
theorem cover (r c : Nat) (h : Packet r) (e : r ≤ 2*c) : 614 ≤ c := by
  have a := rankFloor r h
  omega
theorem matching (r m : Nat) (h : Packet r) (a : r ≤ 3*m) : 409 ≤ m := by
  have b := rankFloor r h
  omega
theorem cycleCost (l : Nat) (a : 2 ≤ l) : l ≤ 3*(l/2) := by omega
theorem combine (L : List Nat) (h : ∀ x ∈ L, 2 ≤ x) :
    L.sum ≤ 3*(L.map (fun x => x/2)).sum := by
  induction L with
  | nil => simp
  | cons x t ih =>
    have a := cycleCost x (h x (by simp))
    have b := ih (fun y m => h y (by simp [m]))
    simp only [List.map_cons,List.sum_cons]
    omega
#print axioms rankFloor
#print axioms cover
#print axioms matching
#print axioms cycleCost
#print axioms combine
end S683
