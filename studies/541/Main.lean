import Std
namespace Study541

theorem repeated (x : Int) (p s : Int) (h : p*s=55) :
    54*x+x=p*(s*x) := by
  rw [← Int.mul_assoc,h]
  omega
theorem missing (l r : List Int) (x k p : Int)
    (h : (l++(x::r)).sum=p*k) : (l++r).sum+x=p*k := by
  have e (u v : List Int) : (u++v).sum=u.sum+v.sum := by
    induction u with
    | nil => simp
    | cons x u ih => simp [ih, Int.add_assoc]
  simp only [e,List.sum_cons] at *
  omega
theorem linear (l : List Int) (a b : Int) :
    (l.map (fun x => a+b*x)).sum = (l.length:Int)*a+b*l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Int.natCast_add,
      Int.natCast_one,Int.add_mul,Int.one_mul,Int.mul_add]
    omega

-- audit
#print axioms repeated
#print axioms missing
#print axioms linear
end Study541
