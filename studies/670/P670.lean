import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S670
def total (a b c : Int) := 3250*a*a + 185250*(b*b+2*a*c) + 20933250*c*c
def root (r a b c : Int) := (a+b*r+c*r*r)^2
def cubic (r h a b c : Int) :=
  4*a*a + 338*(b*b+2*a*c) + 6*h*b*c + 44354*c*c - root r a b c
theorem multiplicities (i j : Nat) (count : i+j=3249)
    (tr : 57+7*i=8*j) : i=1729 ∧ j=1520 := by omega
theorem reduction : 153%2=1 ∧ 798%2=0 ∧ 4%2=0 := by decide
theorem cost : total (-36) 13 2 = 92576250 ∧
    root 4 (-36) 13 2 = 2304 ∧ cubic 4 186 (-36) 13 2 = 217762 := by decide
theorem elimination (m k : Nat) (par : m+k ≤ 1520)
    (h : 2304*m+217762*k ≤ 92576250) :
    215458*(m+3*k) ≤ 2*92576250+210850*1520 := by omega
theorem rank (m k r : Nat) (dim : m+3*k+r=3250)
    (par : m+k ≤ 1520) (tr : 2304*m+217762*k ≤ 92576250) :
    904 ≤ r := by
  have z := elimination m k par tr
  omega
theorem witness :
    1107+413=1520 ∧ 1107+3*413+904=3250 ∧
    2304*1107+217762*413 ≤ 92576250 := by decide
#print axioms multiplicities
#print axioms reduction
#print axioms cost
#print axioms elimination
#print axioms rank
#print axioms witness
end S670
