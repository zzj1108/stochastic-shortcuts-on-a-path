import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S698
def charge (k j : Nat) := if k ≤ j+1 then 12 else if k ≤ j+3 then 6
                          else if k ≤ j+5 then 4 else 3
theorem price (k j t : Nat) (pos : 0 < t) (h : k+1 ≤ j+2*t) :
    12 ≤ (charge k j)*t := by
  unfold charge
  split
  · omega
  · split
    · omega
    · split <;> omega
def loadAt (k a b c d : Nat) :=
  charge k 0*a + charge k 1*b + charge k 2*c + charge k 3*d
theorem localCost (k a b c d : Nat)
    (cnt : a+b+c+d=k) (size : k ≤ 10)
    (three : k=3 → c+d ≤ 1)
    (four : k=4 → d ≤ 1)
    (six : k=6 → d ≤ 3)
    (eight : k=8 → d ≤ 6) :
    loadAt k a b c d ≤ 30 := by
  have v : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 := by omega
  rcases v with v|v|v|v|v|v|v|v|v|v|v <;> subst v <;>
    simp [loadAt,charge] at * <;> omega
theorem volume (u w z P : Nat) (cap : 12*u ≤ 30*P+12*w+12*z)
    (margin : 290+w ≤ u) : 116 ≤ P+z := by omega
#print axioms price
#print axioms localCost
#print axioms volume
end S698
