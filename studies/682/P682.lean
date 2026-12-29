import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S682
def sum (xs : List Bool) := xs.foldr (fun x y => x ^^ y) false
theorem double (xs : List Bool) :
    sum (xs ++ xs) = false := by
  have dist : ∀ a b : List Bool, sum (a++b) = (sum a ^^ sum b) := by
    intro a b
    induction a with
    | nil => simp [sum]
    | cons x t ih =>
      change (x ^^ sum (t++b)) = (x ^^ sum t ^^ sum b)
      rw [ih,Bool.xor_assoc]
  rw [dist]
  simp
theorem row (r s t : Bool) (decomp : (s ^^ t) = r)
    (diag : (t ^^ r)=false) : s=false ∧ t=r := by
  cases r <;> cases s <;> cases t <;> simp_all
theorem transfer (a b c d : Bool) (h : (a ^^ b)=(c ^^ d)) :
    (a ^^ c)=(b ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all
theorem lift (m n h : Int) (a : m%2=n%2)
    (b : h=4*m) : (h-4*n)%8=0 := by omega
#print axioms double
#print axioms row
#print axioms transfer
#print axioms lift
end S682
