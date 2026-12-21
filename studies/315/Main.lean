import Std
namespace Study315
theorem saturate (x y : Int) (u : x≤49) (v : y≤49*49)
 (e : x+y=50*49) : x=49 := by omega
theorem count (a b c : Nat) (e : a+b=50) (h : 7*a=7*b)
 (l : b≤c) (u : 6*c≤56) : False := by omega
#print axioms saturate
#print axioms count
end Study315
