import Std
namespace Study380

theorem hubCount (a h w q e : Nat) (wt : 58≤w) (sum : w=a+h)
    (big : w≤3*a) (even : h%2=0) (pos : h>0)
    (total : a*h≤269) (budget : q≤158)
    (bound : 2*e≤2*a+h*(h-1)) (rem : a*h≤q+e)
    (minset : w=58 → e≤57) : h=2 := by
  have p : 20*h≤a*h := Nat.mul_le_mul_right h (by omega)
  have small : h≤13 := by omega
  have p' : 45*h≤a*h := Nat.mul_le_mul_right h (by omega)
  have t : h=2 ∨ h=4 := by omega
  rcases t with g|g
  · exact g
  · subst h
    simp only [Nat.reduceSub,Nat.reduceMul] at bound
    have := minset (by omega)
    omega

theorem adjacent (a b c f n : Nat) (split : a=b+c) (l : b≤28) (r : c≤28)
    (supp : f≤a+2) (inside : n=b+1)
    (expansion : 0<n → n<57 → n+56≤f) : False := by
  have := expansion (by omega) (by omega)
  omega

theorem separate (a neither both single r : Nat)
    (size : 58≤a+2) (split : a=neither+both+single)
    (cap : both≤1) (expansion : 0<neither → 56+neither≤a)
    (active : single≤r) : 55≤r := by
  by_cases k : 0<neither
  · have := expansion k
    omega
  · omega

def Geometry (a r : Nat) : Prop :=
    (∃ b c f n : Nat, a=b+c ∧ b≤28 ∧ c≤28 ∧ f≤a+2 ∧ n=b+1 ∧
       (0<n → n<57 → n+56≤f)) ∨
    (∃ u v x : Nat, a=u+v+x ∧ v≤1 ∧ (0<u → 56+u≤a) ∧ x≤r)

def RankTwo (w q r : Nat) : Prop :=
  ∃ a h e : Nat, w=a+h ∧ w≤3*a ∧ h%2=0 ∧ 0<h ∧ a*h≤269 ∧
    2*e≤2*a+h*(h-1) ∧ a*h≤q+e ∧ (w=58 → e≤57) ∧ (h=2 → Geometry a r)

theorem eliminate (w q r : Nat) (low : 58≤w) (budget : q≤158)
    (small : r≤54) (data : RankTwo w q r) : False := by
  obtain ⟨a,h,e,l,m,n,o,p,f,g,j,k⟩ := data
  have hh := hubCount a h w q e low l m n o p budget f g j
  rcases k hh with ⟨b,c,x,y,b1,b2,b3,b4,b5,b6⟩|⟨u,v,x,b1,b2,b3,b4⟩
  · exact adjacent a b c x y b1 b2 b3 b4 b5 b6
  · have := separate a u v x r (by omega) b1 b2 b3 b4
    omega

theorem finalBound (t : Nat) (ev : t%2=0)
    (h : t≤3020 → ∃ w q r m : Nat, 58≤w ∧ 19*q≤t ∧ 2*r≤m ∧
       27*m+r≤t ∧ RankTwo w q r) : 3022≤t := by
  by_cases k : t≤3020
  · obtain ⟨w,q,r,m,a,b,c,d,f⟩ := h k
    exact (eliminate w q r a (by omega) (by omega) f).elim
  · omega

-- audit
#print axioms hubCount
#print axioms adjacent
#print axioms separate
#print axioms eliminate
#print axioms finalBound
end Study380
