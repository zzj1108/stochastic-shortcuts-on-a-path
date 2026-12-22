import Std
namespace Study550

theorem tuples : 6*504=3024 ∧ 6*14=84 ∧ 3024-84=2940 ∧ 84*36=3024 := by decide
theorem exampleFails (l m : Int) (a : m%11=5) (b : (l+m)%11=2) :
    (2*l+m)%11≠4 := by omega
theorem complement (a b s x : Int) (p : a+b=s-x) :
    b=s-x-a ∧ a=s-x-b := by omega

-- audit
#print axioms tuples
#print axioms exampleFails
#print axioms complement
end Study550
