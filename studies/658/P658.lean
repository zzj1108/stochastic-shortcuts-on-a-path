import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S658
theorem privateEntry (h ah ha : Bool)
    (e : (h ^^ ah ^^ ha) = true)
    (x : h = false ∧ ha = false)
    (y : ah = false) : False := by simp [x.1,x.2,y] at e

theorem cover (l r : Nat) (n : 5 ≤ l)
    (x : l ≤ 2*r) : 3 ≤ r := by omega

theorem capacity (u p : Nat) (h : u ≤ 10*p+6)
    (k : p ≤ 52) : u ≤ 526 := by omega

theorem firstHub (u : Nat) (h : u ≤ 526)
    (j : 24 * 34 ≤ u + 276) : False := by omega

theorem bootstrap (u p w : Nat) (a : w ≤ 23)
    (b : u ≤ 3*p+w+12) (c : p ≤ 52) : u ≤ 191 := by omega

theorem secondHub (u : Nat) (h : u ≤ 191)
    (j : 7*34 ≤ u+21) : False := by omega

theorem privatePrice (p w : Nat) (a : w ≤ 5)
    (b : 3*54 ≤ 3*p+w) : 53 ≤ p := by omega

theorem secondPass (p u : Nat) (h : p ≤ 52)
    (j : u ≤ 3*p+23+12) : u ≤ 191 := by omega

theorem finalPass (p w : Nat) (a : w ≤ 6)
    (b : 3*54 ≤ 3*p+w) : 52 ≤ p := by omega
theorem thirdPass (p u : Nat) (a : p ≤ 52) (b : u ≤ 3*p+6+12) (j : 6*34 ≤ u+15) : False := by omega
#print axioms thirdPass
#print axioms privateEntry
#print axioms cover
#print axioms capacity
#print axioms firstHub
#print axioms bootstrap
#print axioms secondHub
#print axioms privatePrice
#print axioms secondPass
#print axioms finalPass
end S658
