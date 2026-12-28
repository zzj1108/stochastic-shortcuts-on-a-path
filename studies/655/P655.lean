import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S655
theorem cutSmall (n m t : Nat) (a : 25*n ≤ t)
    (b : t ≤ 2*m) (c : m ≤ 28)
    (one : n = 1 → 57 ≤ t) (two : n = 2 → 112 ≤ t) :
    n = 0 := by omega

theorem edgeMask (c d f : Bool) :
    (c ^^ d ^^ f ^^ f) = (c ^^ d) := by
  cases c <;> cases d <;> cases f <;> decide

theorem four (m h : Nat) (g : h = 0 ∨ h ≥ 5)
    (a : h ≤ m) (j : m ≤ 4) : h = 0 := by omega

theorem six (m h : Nat) (a : h ≥ 5) (j : h ≤ m)
    (k : m ≤ 6) (p : m%2=0) :
    m = 6 ∧ (h = 6 ∨ h = 5) := by omega

theorem split (m a b : Nat) (i : m = a+b)
    (x : 3 ≤ a) (y : 3 ≤ b) (l : m ≤ 6) :
    a = 3 ∧ b = 3 := by omega

theorem singleCorner (j a : Nat) (h : a = 2*j)
    (g : a ≤ 2) (i : a > 0) : j = 1 := by omega

theorem projection (h m n w : Bool) (a : (h ^^ m ^^ n) = w)
    (b : w = false) : h = (m ^^ n) := by
  cases h <;> cases m <;> cases n <;> simp_all
#print axioms cutSmall
#print axioms edgeMask
#print axioms four
#print axioms six
#print axioms split
#print axioms singleCorner
#print axioms projection
end S655
