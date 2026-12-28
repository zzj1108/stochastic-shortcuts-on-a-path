import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S651
theorem binaryCancel (a b : Bool) :
    (a ^^ b ^^ b) = a := by cases a <;> cases b <;> decide

theorem codeCount (s n : Nat) (h : (2*n-1)*58 ≤ s*n)
    (lim : s ≤ 115) : n ≤ 58 := by
  have p := Nat.mul_le_mul_right n lim
  omega

theorem twoWords (a b c s : Nat)
    (x : a+b ≥ 58) (y : b+c ≥ 58) (z : a+c ≥ 58)
    (h : a+b+c ≤ s) : s ≥ 87 := by omega

theorem rankCost (s r b l : Nat) (x : s ≤ l)
    (y : l + 2*(s-r) ≤ 2*b) (h : s ≥ 87)
    (j : r ≤ 12) : b ≥ 119 := by omega

theorem rankTwo (a b c : Nat) (ac : 0 < a)
    (h : a+b ≥ 58) (nontriv : b+c > 0)
    (p : (a+b)%2=0) (q : (a+c)%2=0) :
    112 ≤ a*b+c*(a+b) := by
  by_cases t : 2 ≤ c
  · have g := Nat.mul_le_mul_right (a+b) t
    omega
  by_cases v : c = 1
  · have bb : 1 ≤ b := by omega
    have g := Nat.mul_le_mul_left (a-1) (show 1 ≤ b by omega)
    rw [Nat.sub_mul a 1 b,Nat.one_mul,Nat.mul_one] at g
    have r := Nat.mul_le_mul_right b (show 1 ≤ a by omega)
    rw [Nat.one_mul] at r
    rw [v,Nat.one_mul]
    omega
  · have aa : 2 ≤ a := by omega
    have bb : 2 ≤ b := by omega
    have g := Nat.mul_le_mul_left (a-2) bb
    rw [Nat.sub_mul a 2 b,Nat.sub_mul a 2 2] at g
    have r := Nat.mul_le_mul_right b aa
    omega

theorem evenWeight (b : Nat) (h : 115 ≤ b) (e : b%2=0) :
    116 ≤ b := by omega
#print axioms binaryCancel
#print axioms codeCount
#print axioms twoWords
#print axioms rankCost
#print axioms rankTwo
#print axioms evenWeight
end S651
