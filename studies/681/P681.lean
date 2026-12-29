import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S681
theorem cancelUnit (x y a b : Int)
    (hx : x=1 ∨ x= -1) (hy : y=1 ∨ y= -1)
    (h : (x*y*a-x*y*b)%4=0) : a%4=b%4 := by
  rcases hx with h1|h1 <;> rcases hy with h2|h2 <;>
    simp [h1,h2] at h <;> omega
theorem step (x y : Int) (h : (x-y)%4=0) : x%4=y%4 := by omega
theorem path (xs : List Int) (a : Int)
    (h : ∀ u ∈ xs, u%4=a%4) : xs.sum%4=((xs.length:Int)*a)%4 := by
  induction xs with
  | nil => simp
  | cons x t ih =>
    have l := h x (by simp)
    have b := ih (fun y k => h y (by simp [k]))
    simp only [List.sum_cons,List.length_cons,Int.natCast_add,
      Int.natCast_one,Int.add_mul,Int.one_mul]
    omega
theorem oddDegree (xs : List Int) (a : Int)
    (h : ∀ u ∈ xs, u%4=a%4) (s : xs.sum%4=0)
    (d : xs.length=57) : a%4=0 := by
  have e := path xs a h
  rw [d] at e
  norm_cast at e
  omega
theorem symCount (a t : Int) (s : a=57*3136-4*t) : a%4=0 := by omega
theorem skewReverse (x : Int) (h : x%2=0) : (-x)%4=x%4 := by omega
#print axioms cancelUnit
#print axioms step
#print axioms path
#print axioms oddDegree
#print axioms symCount
#print axioms skewReverse
end S681
