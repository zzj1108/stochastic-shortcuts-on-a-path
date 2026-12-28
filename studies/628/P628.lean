import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S628
theorem dimension (x y : Int) (size : x+y=3249)
    (tr : 57+7*x-8*y=0) : x=1729 ∧ y=1520 := by omega
theorem denominator : 65*15=975 ∧ 975%2=1 ∧ 399%2=1 := by decide
theorem square (a b c : Int) (s : (a-b-c)%2=0) :
    (a-64*b+399-(1+b+c))%2=0 := by omega
theorem rankStep (L : List Int) (h : ∀ t ∈ L, t≤2) :
    L.sum≤2*(L.length:Int) := by
  induction L with
  | nil => simp
  | cons u L ih =>
    have a:=h u (by simp)
    have b:=ih (fun t ht => h t (by simp [ht]))
    simp only [List.sum_cons,List.length_cons]
    omega
theorem rankBound (d f r x y : Int) (high : r≤x) (hx : x≤2*d)
    (hy : y≤2*f) (loss : 1520≤r+y) : 760≤d+f := by omega
theorem support (d r z : Int) (h : 1520≤r) (s : r+1≤z)
    (upper : z≤3*d) : 1521≤z ∧ 507≤d := by omega
theorem tight (d f r : Int) (x : r≤2*d)
    (y : 1520≤r+2*f) (e : d+f=760) : r=2*d := by omega
theorem nullity (d f k : Int) (h : 1520≤2*d+2*f-k)
     : k≤2*(d+f-760) := by omega
theorem addTwo (u v w : Bool) : (u ^^ v) ^^ (v ^^ w) = u ^^ w := by
 cases u <;> cases v <;> cases w <;> decide
#print axioms dimension
#print axioms denominator
#print axioms square
#print axioms rankStep
#print axioms rankBound
#print axioms support
#print axioms tight
#print axioms nullity
#print axioms addTwo
end S628
