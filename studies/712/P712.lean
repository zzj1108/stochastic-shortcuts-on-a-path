import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S712
def parity : List Bool → Bool
 | [] => false
 | x::xs => x ^^ parity xs
theorem pair (x : Bool) (xs : List Bool) :
    parity (x::x::xs)=parity xs := by cases x <;> simp [parity]
theorem read (a b c d e : Bool)
    (h : (a ^^ b ^^ c) = (d ^^ e)) (p : a=false)
    (q : c=false) (s : d=false) : b=e := by
  subst a; subst c; subst d; simpa using h
#print axioms pair
#print axioms read
end S712
