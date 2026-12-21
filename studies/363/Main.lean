import Std
namespace Study363

theorem hubs (a h w q edges : Nat) (nw : 58≤w) (sum : w=a+h)
    (big : w≤3*a) (even : h%2=0) (pos : h>0)
    (total : a*h≤3*q) (budget : q≤121)
    (bound : 2*edges ≤ 2*a+h*(h-1)) (rem : a*h≤q+edges) : h=2 := by
  have p : 20*h≤a*h := Nat.mul_le_mul_right h (by omega)
  have small : h≤18 := by omega
  by_cases t : 8≤h
  · have l : 40*h≤a*h := Nat.mul_le_mul_right h (by omega)
    have y : h=8 := by omega
    subst h
    omega
  · have e : h=2 ∨ h=4 ∨ h=6 := by omega
    rcases e with e|e|e <;> subst h <;> simp_all <;> omega

theorem forcesSecond (here there : Bool)
    (x : here=true) (zero : (here ^^ there)=false) : there=true := by
  cases here <;> cases there <;> simp_all

theorem reverseRoot (u v : Bool) (one : u=true) (zero : (u ^^ v)=false) :
    v=true := forcesSecond u v one zero

theorem adjacent (a b c f n : Nat) (split : a=b+c)
    (l : b≤28) (r : c≤28) (supp : f≤a+2)
    (inside : n=b+1) (expansion : 0<n → n<57 → n+56≤f) : False := by
  have := expansion (by omega) (by omega)
  omega

theorem separate (a neither both single roots m : Nat)
    (size : 58≤a+2) (split : a=neither+both+single)
    (cap : both≤1) (expansion : 0<neither → 56+neither≤a)
    (active : single≤roots) (points : 2*roots≤m) (budget : m≤84) : False := by
  by_cases k : 0<neither
  · have := expansion k
    omega
  · omega

def HubData (a : Nat) : Prop :=
    (∃ b c f n : Nat, a=b+c ∧ b≤28 ∧ c≤28 ∧ f≤a+2 ∧ n=b+1 ∧
       (0<n → n<57 → n+56≤f)) ∨
    (∃ u v x r m : Nat, a=u+v+x ∧ v≤1 ∧ (0<u → 56+u≤a) ∧
       x≤r ∧ 2*r≤m ∧ m≤84)

theorem finalBound (t : Nat)
    (small : t≤2299 → ∃ a h w q e : Nat, 58≤w ∧ w=a+h ∧ w≤3*a ∧
       h%2=0 ∧ 0<h ∧ a*h≤3*q ∧ q≤121 ∧ 2*e≤2*a+h*(h-1) ∧ a*h≤q+e ∧
       (h=2 → HubData a)) : 2300≤t := by
  by_cases y : t≤2299
  · obtain ⟨a,h,w,q,e,b,c,d,f,g,i,j,k,l,n⟩ := small y
    have hh := hubs a h w q e b c d f g i j k l
    rcases n hh with ⟨p,r,u,v,p1,p2,p3,p4,p5,p6⟩|⟨p,r,u,v,m,p1,p2,p3,p4,p5,p6⟩
    · exact (adjacent a p r u v p1 p2 p3 p4 p5 p6).elim
    · exact (separate a p r u v m (by omega) p1 p2 p3 p4 p5 p6).elim
  · omega

-- audit
#print axioms hubs
#print axioms forcesSecond
#print axioms reverseRoot
#print axioms adjacent
#print axioms separate
#print axioms finalBound
end Study363
