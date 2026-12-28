import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S623
theorem eliminate (ab ba ac ca ad tda ad2 d2a ada atd da adt d dt jd dj c : Int)
    (cross : (c-ab-ba-da-adt-d-dt)%2=0)
    (left : (ab-ac-ad2-atd)%2=0)
    (right : (ba-ca-ada-d2a)%2=0)
    (sqL : (ad2-ad-jd)%2=0) (sqR : (d2a-tda-dj)%2=0) :
    (c+ac+ca-(ad+adt+da+tda+d+dt+ada+atd+jd+dj))%2=0 := by omega
theorem matchParity (p q u v a b g : Int)
    (prod : (g-a-b-p)%2=0) (outer : (q-u-v-a-b)%2=0) :
    (p+q-g-u-v)%2=0 := by omega
theorem oddCase (m c l r : Int) (id : (m-c-l-r)%2=0) (mark : c=1)
    (equal : l=r) : m%2=1 := by omega
theorem signSplit (s t a b c : Bool) :
    ((s ^^ a ^^ b) ^^ (t ^^ b ^^ c) ^^ (s ^^ t)) = (a ^^ c) := by
  cases s <;> cases t <;> cases a <;> cases b <;> cases c <;> decide
theorem exclude (m : Int) (odd : m%2=1) (extreme : m=0 ∨ m=56) : False := by omega
#print axioms eliminate
#print axioms matchParity
#print axioms oddCase
#print axioms signSplit
#print axioms exclude
end S623
