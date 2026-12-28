import Std
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
namespace S622
structure Quad where
  a : Int
  b : Int
  c : Int
  d : Int
def update (u h p : Int) (x : Quad) : Quad :=
 ⟨x.b,x.c,x.d,((169+u)*x.c+h*x.b-(3192+57*u)*x.a)%p⟩
def walk (u h p : Int) : Nat → Quad
| 0 => ⟨3250,0,185250,0⟩
| n+1 => update u h p (walk u h p n)
def test (u h : Int) (p : Nat) : Bool :=
 let r := walk u h p p
 let s := walk u h p (2*p)
 let t := walk u h p (3*p)
 r.a==0 && s.a==(185250%(p:Int)) && t.a==0
def pass (u h : Int) := [7,11,17,23].all (test u h)
def w (x : Int) := x^4-169*x^2+3192
def check (i j : Nat) : Bool :=
 let r : Int := (i:Int)-57
 let s : Int := (j:Int)-57
 let z := (r-s)*(57+r*s)
 let a := s*w r-r*w s
 let b := (57-s*s)*w r-(57-r*r)*w s
 if z=0 then decide (a≠0) else
 if a%z≠0 ∨ b%z≠0 then true else
 let u:=a/z
 let h:=b/z
 if u < -3080 ∨ 3080<u ∨ h≤0 ∨ 3136<h ∨ u%2≠0 ∨ h%2≠0 then true else
 !(pass u h) || (u==3080 && h==3136)
def pairOK (j : Nat) := (List.range j).all (fun i => check i j)
def zeroOK (d : Nat) := decide (d=0 ∨ 3192%d≠0 ∨ (3250*d*d)%(3192+d*d)≠0)
theorem evenCase : (List.range 58).all zeroOK = true := by decide +kernel
theorem zeroImpossible (d : Nat) (lo : 0<d) (hi : d≤57) (m : 3192%d=0)
    (q : (3250*d*d)%(3192+d*d)=0) : False := by
  have v := List.all_eq_true.mp evenCase d (List.mem_range.mpr (by omega))
  simp [zeroOK,m,q] at v
  omega
theorem trMixed (r a b : Int) (hr : r≠0) (nm : a+3*b=3250)
    (tr : r*(a-b)=0) : False := by
  rcases Int.mul_eq_zero.mp tr with h|h <;> omega
theorem trPairs (r a b : Int) (hr : r≠0) (nm : 2*a+2*b=3250)
    (tr : r*(a-b)=0) : False := by
  rcases Int.mul_eq_zero.mp tr with h|h <;> omega
theorem allPairs : (List.range 115).all pairOK=true := by decide +kernel
theorem covered (i j : Nat) (u : i<j) (v : j<115) : check i j=true :=
  List.all_eq_true.mp (List.all_eq_true.mp allPairs j (List.mem_range.mpr v)) i (List.mem_range.mpr u)
theorem conclude (i j : Nat) (u : i<j) (v : j<115)
    (x y z : Int) (hz : z≠0) (dx : x%z=0) (dy : y%z=0)
    (r s : Int) (a : r=(i:Int)-57) (b : s=(j:Int)-57)
    (d : z=(r-s)*(57+r*s)) (e : x=s*w r-r*w s)
    (f : y=(57-s*s)*w r-(57-r*r)*w s)
    (lo : -3080≤x/z) (hi : x/z≤3080) (hp : 0<y/z) (hq : y/z≤3136)
    (ue : (x/z)%2=0) (he : (y/z)%2=0) (t : pass (x/z) (y/z)=true) :
    x/z=3080 ∧ y/z=3136 := by
  have g := covered i j u v
  simp only [check,← a,← b,← d,← e,← f] at g
  simpa [hz,dx,dy,Int.not_lt.mpr lo,Int.not_lt.mpr hi,Int.not_le.mpr hp,
    Int.not_lt.mpr hq,ue,he,t] using g
#print axioms evenCase
#print axioms zeroImpossible
#print axioms trMixed
#print axioms trPairs
#print axioms allPairs
#print axioms covered
#print axioms conclude
end S622
