import Std
namespace Study504

theorem longOdd (n k : Nat) (h : 106≤n) (l : 7≤k) (u : k*(n-70)≤2*n) :
    False := by
  have a := Nat.mul_le_mul_right (n-70) l
  omega
theorem pentagon (n : Nat) (a : 106≤n) (b : n-5≤5*18) : False := by omega
theorem split (p q d : Nat) (x : d+p+q=162) (h : d≤56)
    (a : 55*(p+1)≤3080) (b : 55*(q+1)≤3080) :
    51≤p ∧ 51≤q ∧ 52≤d := by omega

-- audit
#print axioms longOdd
#print axioms pentagon
#print axioms split
end Study504
