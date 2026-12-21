import Std
namespace Study409

theorem cancel (a b c x y z : Nat) :
    ((a+x+y)%2+(b+y+z)%2+(c+z+x)%2)%2=(a+b+c)%2 := by omega

theorem recover (s r t : Nat) (bit : (s+r+t)%2=1) :
    s%2=1 ∨ r%2=1 ∨ t%2=1 := by omega

theorem product (x : Int) (p : x=1 ∨ x= -1) : (-x)*x= -1 := by
  rcases p with rfl|rfl <;> decide
theorem constant (w s : Nat) (h : (56*w+s-w)%2=0) : w%2=s%2 := by omega
theorem count : 1+3*56=169 := by decide

-- audit
#print axioms cancel
#print axioms recover
#print axioms product
#print axioms constant
#print axioms count
end Study409
