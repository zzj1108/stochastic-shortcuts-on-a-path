import Std
namespace Study432

theorem paired (x y : Bool) (h : (x ^^ y)=false) : x=y := by
  cases x <;> cases y <;> simp_all
theorem switched (x y v : Bool) : ((x ^^ v) ^^ (y ^^ v)) = (x ^^ y) := by
  cases x <;> cases y <;> cases v <;> decide
theorem orient (x n : Nat) (a : x≤n) (h : n≤112) : x≤56 ∨ n-x≤56 := by omega
theorem grid (a b c d : Nat) (r : a+c=56) (s : b+d=56) :
    a*d+b*c+2*(a*b)=56*(a+b) := by
  have h := congrArg (fun x => a*x) s
  have k := congrArg (fun x => b*x) r
  simp only [Nat.mul_add, Nat.mul_comm b a, Nat.mul_comm a 56, Nat.mul_comm b 56] at h k
  omega

-- audit
#print axioms paired
#print axioms switched
#print axioms orient
#print axioms grid
end Study432
