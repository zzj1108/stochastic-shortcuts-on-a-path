import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S822
theorem joint (a b c r t k d z m j : Nat)
    (p : a+b+c+j=r+t+56*(k+d)) (u : z ≤ 57)
    (e : 2*(k+d)*z ≤ a) (f : (57-z)*m ≤ b+c) :
    2*(k+d)*z+(57-z)*m+j ≤ r+t+56*(k+d) ∧
    2*(k+d)*z+(57-z)*m ≤ r+t+56*(k+d) := by
  have w : z ≤ 57 ∧ 2*(k+d)*z+(57-z)*m+j ≤ r+t+56*(k+d) := ⟨u,by omega⟩
  omega
#print axioms joint
end S822
