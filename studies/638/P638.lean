import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S638
theorem odd (x y z : Bool) (h : (x ^^ y)=false) (k : (y ^^ z)=false) : x=z := by
  cases x <;> cases y <;> cases z <;> simp_all
theorem uniform (h c a b f : Bool)
    (u : h=(c ^^ a ^^ b)) (v : h=(c ^^ b ^^ f)) (w : h=(c ^^ f ^^ a)) :
    h=c ∧ a=b ∧ b=f := by
  cases h <;> cases c <;> cases a <;> cases b <;> cases f <;> revert u v w <;> decide
theorem switch (s t d b : Bool) (h : (s ^^ t ^^ d)=b) :
    (s ^^ (t ^^ d)) = b := by
  cases s <;> cases t <;> cases b <;> cases d <;> revert h <;> decide
theorem hex (a b c d e f : Bool) :
    ((a ^^ b) ^^ (c ^^ d) ^^ (e ^^ f)) = (a ^^ b ^^ c ^^ d ^^ e ^^ f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
theorem coeff (e l : Int) (h : l=55+e-(3080-e)) :
    l=2*e-3025 ∧ l%2=1 ∧ l≠0 := by omega
theorem skew (x y z : Int) (a : x= -y) (b : x= -z) (c : y= -z) :
    x=0 ∧ y=0 ∧ z=0 := by omega
def bad (d : Nat) := decide (d=0 ∨ 3192%d≠0 ∨ (3250*d*d)%(3192+d*d)≠0)
theorem trial : (List.range 58).all bad=true := by decide +kernel
theorem nonIntegral (d : Nat) (a : 0<d) (b : d≤57) (c : 3192%d=0)
    (h : (3250*d*d)%(3192+d*d)=0) : False := by
  have f:=List.all_eq_true.mp trial d (List.mem_range.mpr (by omega))
  simp [bad,c,h] at f
  omega
theorem final (e : Int) (pos : 2*e-3080=3080) : e=3080 := by omega
theorem oddPentagon (m : Int) (h : m%2=1) (t : m=0 ∨ m=56) : False := by omega
theorem killCentre (c x y z : Int) (p : (c+x+y)%2=0) (q : (c+y+z)%2=0) (r : (c+z+x)%2=0) : c%2=0 := by omega
theorem propagate (x y : Int) (h : 56*x=56*y) : x=y := by omega
#print axioms killCentre
#print axioms propagate
#print axioms odd
#print axioms uniform
#print axioms switch
#print axioms hex
#print axioms coeff
#print axioms skew
#print axioms trial
#print axioms nonIntegral
#print axioms final
#print axioms oddPentagon
end S638
