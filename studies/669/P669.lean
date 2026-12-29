import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S669
def total (a b c : Int) := 3250*a*a + 185250*(b*b+2*a*c) + 20933250*c*c
def root (r a b c : Int) := (a+b*r+c*r*r)^2
def cubic (r h a b c : Int) :=
  4*a*a + 338*(b*b+2*a*c) + 6*h*b*c + 44354*c*c - root r a b c
theorem cost1 : total (6384) (0) (-56) = 65646672000 ∧
    root 1 (6384) (0) (-56) = 40043584 := by decide
theorem rank1 (m d : Nat)
    (dim : m+d=3250)
    (tr : 40043584*m ≤ 65646672000) : 1611 ≤ d := by omega
theorem cost2 : total (6213) (0) (-53) = 62254374000 ∧
    root 2 (6213) (0) (-53) = 36012001 := by decide
theorem rank2 (m d : Nat)
    (dim : m+d=3250)
    (tr : 36012001*m ≤ 62254374000) : 1522 ≤ d := by omega
theorem cost3 : total (5928) (0) (-48) = 57015504000 ∧
    root 3 (5928) (0) (-48) = 30206016 := by decide
theorem rank3 (m d : Nat)
    (dim : m+d=3250)
    (tr : 30206016*m ≤ 57015504000) : 1363 ≤ d := by omega
theorem cost14 : total (-4731) (0) (139) = 233549862000 ∧
    root 14 (-4731) (0) (139) = 506835169 := by decide
theorem rank14 (m d : Nat)
    (dim : m+d=3250)
    (tr : 506835169*m ≤ 233549862000) : 2790 ≤ d := by omega
theorem cost6 : total (-820) (-99) (7) = 2899994500 ∧
    root 6 (-820) (-99) (7) = 1350244 ∧
    cubic 6 (-266) (-820) (-99) (7) = 4051228 := by decide
theorem rank6 (m k d : Nat)
    (dim : m+3*k+d=3250)
    (tr : 1350244*m + 4051228*k ≤ 2899994500) : 1103 ≤ d := by omega
theorem cost7 : total (-803) (-111) (6) = 3346622500 ∧
    root 7 (-803) (-111) (6) = 1653796 ∧
    cubic 7 (-384) (-803) (-111) (6) = 4964178 := by decide
theorem rank7 (m k d : Nat)
    (dim : m+3*k+d=3250)
    (tr : 1653796*m + 4964178*k ≤ 3346622500) : 1227 ≤ d := by omega
theorem cost12 : total (-425) (-47) (19) = 5561364250 ∧
    root 12 (-425) (-47) (19) = 3052009 ∧
    cubic 12 (-34) (-425) (-47) (19) = 9152399 := by decide
theorem rank12 (m k d : Nat)
    (dim : m+3*k+d=3250)
    (tr : 3052009*m + 9152399*k ≤ 5561364250) : 1428 ≤ d := by omega
#print axioms cost1
#print axioms rank1
#print axioms cost2
#print axioms rank2
#print axioms cost3
#print axioms rank3
#print axioms cost14
#print axioms rank14
#print axioms cost6
#print axioms rank6
#print axioms cost7
#print axioms rank7
#print axioms cost12
#print axioms rank12
end S669
