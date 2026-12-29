import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S701
theorem splitCost (g k l t : Int)
    (h : g*k+(g-l)*(g-2*k) ≤ 2*t) :
    g*g+(g-2*k)*(g-2*l) ≤ 4*t := by
  have e : g*g+(g-2*k)*(g-2*l) = 2*(g*k+(g-l)*(g-2*k)) := by
    have twice : ∀ x : Int, 2*x=x+x := by intro x; omega
    simp only [twice,Int.sub_mul,Int.mul_sub,Int.mul_add,Int.add_mul,Int.mul_comm l g,Int.mul_comm k l, Int.mul_comm k g]
    omega
  omega
theorem cover (g k l t : Int)
    (h : g*k+(g-l)*(g-2*k) ≤ 2*t) (s : 4*t < g*g) :
    g < 2*k ∨ g < 2*l := by
  have e := splitCost g k l t h
  by_cases a : g < 2*k
  · exact Or.inl a
  by_cases b : g < 2*l
  · exact Or.inr b
  have p := Int.mul_nonneg (show 0 ≤ g-2*k by omega) (show 0 ≤ g-2*l by omega)
  omega
#print axioms splitCost
#print axioms cover
end S701
