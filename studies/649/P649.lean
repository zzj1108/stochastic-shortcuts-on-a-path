import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S649
theorem fiveHubs (u s : Nat) (h : 5*54 ≤ s)
    (j : s ≤ u+10) : 260 ≤ u := by omega

theorem leaves (m tot a : Nat) (h : 2 ≤ m)
    (j : a ≤ m) (k : tot ≤ 2*(m-1))
    (l : 2*(m-a) ≤ tot)
    (nontrivial : a = 1 → 2*(m-a) < tot) : 2 ≤ a := by omega

theorem localBudget (q l h : Nat) (deg : 54 ≤ q)
    (split : q = l+h) (bound : l ≤ 3) : 51 ≤ h := by omega

theorem overlap (h x y u p : Nat) (a : 51 ≤ x)
    (b : 51 ≤ y) (c : x+y ≤ h+1)
    (d : 217 ≤ u) (cost : 9*h + 4*(u-h) ≤ 10*p) :
    138 ≤ p := by omega

theorem small (h x y u p : Nat) (a : 53 ≤ x)
    (b : 53 ≤ y) (c : x+y ≤ h+1) (d : 115 ≤ u)
    (cost : 10*h+4*(u-h) ≤ 10*p) : 109 ≤ p := by omega

theorem weights : ∀ i : Fin 24,
    312 ≤ (2*i.val+6)*(58-(2*i.val+6)) := by decide +kernel

theorem multiplicity (k t : Nat) (light : k ≤ 4)
    (one : t = 1 → k = 6) (two : t = 2 → 8 ≤ k)
    (three : t = 3 → 6 ≤ k) (pos : t > 0) : 4 ≤ t := by omega
#print axioms fiveHubs
#print axioms leaves
#print axioms localBudget
#print axioms overlap
#print axioms small
#print axioms weights
#print axioms multiplicity
end S649
