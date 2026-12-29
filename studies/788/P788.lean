import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S788
inductive Packet (r : Int) : Prop where
  | full (z : Int) (a : r+4*z=3250) (b : 31418*z ≤ 14355250)
  | one (m : Int) (a : m+r=3250) (b : 40043584*m ≤ 65646672000)
  | three (m : Int) (a : m+r=3250) (b : 30206016*m ≤ 57015504000)
  | seven (m k U S T : Int) (a : m+3*k+r=3250)
      (u : U= -1498250+1286*m-102*k)
      (b : S+1653796*m+4964178*k=3346622500)
      (t : T+169*m+313*k=302250)
      (p : 0 ≤ S+120*U+3600*r)
      (d : 2800*r+3024*(1520-2*k) ≤ S+24*T)
theorem rankFloor (r : Int) (h : Packet r) : 1231 ≤ r := by
  cases h with
  | seven m k U S T a u b t p d =>
    by_cases l : r ≤ 1230
    · have c : k ≤ 297 := by omega
      omega
    · omega
  | _ => omega
theorem support (r c j : Int) (h : Packet r) (a : r ≤ 2*c)
    (b : r ≤ 3*j) : 616 ≤ c ∧ 411 ≤ j := by
  have l := rankFloor r h
  omega
#print axioms rankFloor
#print axioms support
end S788
