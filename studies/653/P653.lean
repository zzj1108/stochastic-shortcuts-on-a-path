import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S653
theorem mainRow (q r j hits bad extra : Nat)
    (paths : 56 ≤ hits+bad+extra) (a : hits+1 ≤ r)
    (b : bad ≤ q) (c : extra ≤ j) : 57 ≤ q+r+j := by omega

theorem exceptional (s e : Nat) (x : s ≤ 254)
    (a : 45*e ≤ s-1) : e ≤ 5 := by omega

theorem firstPacking (w s : Nat) (x : s ≤ 254)
    (a : 7 ≤ w → 7*41 ≤ s+21) : w ≤ 6 := by omega

theorem pricing (s w h l b : Nat)
    (a : s = w+h+l) (k : 2*l + 6*h ≤ 2*b) :
    s + 2*h ≤ b+w := by omega

theorem smallPack (s e w : Nat) (a : s ≤ 133)
    (j : e*49 ≤ s-1) (p : 3 ≤ w → 3*48 ≤ s+3) :
    e ≤ 2 ∧ w ≤ 2 := by omega

theorem hubs (s w h b : Nat) (a : 57 ≤ s) (m : b ≤ 127)
    (p : s+2*h ≤ b+w) (j : w ≤ 2)
    (z : w = 0 → s = h) (l : w = 1 → 48 ≤ h) :
    w = 2 ∧ h ≤ 37 := by omega

theorem leaves (h s n : Nat) (p : s+2*h ≤ 129)
    (d : 95 ≤ s) (g : 48 ≤ n+h+1) : n ≥ 30 := by omega

theorem impossible (s h n : Nat) (p : s+2*h ≤ 129)
    (j : 54 ≤ n+h+1) (x : 107+n ≤ s) : False := by omega

theorem extraPoint (i j : Int) (hi : i ≠ 0)
    (hz : i+j=0) : j ≠ 0 := by omega
#print axioms mainRow
#print axioms exceptional
#print axioms firstPacking
#print axioms pricing
#print axioms smallPack
#print axioms hubs
#print axioms leaves
#print axioms impossible
#print axioms extraPoint
end S653
