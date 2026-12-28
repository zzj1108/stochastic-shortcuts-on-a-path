import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S627
theorem degree (x s y : Int) (row : (y-55*x-s)%2=0) : (y-x-s)%2=0 := by omega
theorem reconstruct (e c x y k l a : Int) (eq : (e-c-x-y)%2=0)
    (hx : (k-x-a)%2=0) (hy : (l-y-a)%2=0) : (c-e-k-l)%2=0 := by omega
theorem symmetric (k l x y a b : Int) (hx : (k-x-a)%2=0)
    (hy : (l-y-b)%2=0) (same : x=y) (rho : a=b) : (k-l)%2=0 := by omega
theorem defects (p d k t : Int) (tri : p=2*t) (even : (k-p-d)%2=0) :
    (k-d)%2=0 := by omega
theorem twoEnds (r s v t : Int) (first : (r-v)%2=0)
    (second : (s-t)%2=0) : (r+s-v-t)%2=0 := by omega
theorem split (k d u v : Int) (a : k=2*u) (b : d=u+v)
    (h : 0≤v) : k≤2*d := by omega
theorem globalCost (d e h : Int) (x : 2*e≤6*d) (y : 2*e=2*h) : h≤3*d := by omega
theorem switchConst (x y p q k : Bool) (ha : (x ^^ p)=k)
    (hb : (y ^^ q)=k) : (x ^^ y)=(p ^^ q) := by
  cases x <;> cases y <;> cases p <;> cases q <;> simp_all
theorem noDefect (m d r : Int) (odd : m%2=1) (z : d=0 → r=0)
    (c : r=0 → m=0 ∨ m=56) : d≠0 := by
  intro a
  have t:=c (z a)
  omega
theorem tableBound : (List.range 29).all (fun i =>
  decide (784≤1596-(2*i)*(57-2*i) ∧ 2*i≤56))=true := by decide +kernel
#print axioms degree
#print axioms reconstruct
#print axioms symmetric
#print axioms defects
#print axioms twoEnds
#print axioms split
#print axioms globalCost
#print axioms switchConst
#print axioms noDefect
#print axioms tableBound
end S627
