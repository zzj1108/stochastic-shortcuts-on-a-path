import Std

namespace Study361

theorem flip (q d : Nat) (h : q + 2*d ≤ q + 56) : d ≤ 28 := by omega

theorem surplus (d : Nat) (lo : 2 ≤ d) (hi : d ≤ 27) :
    26 ≤ (d-1)*(28-d) := by
  have e : ∀ x : Fin 26, 26 ≤ (x.val+1)*(26-x.val) := by decide
  have p := e ⟨d-2, by omega⟩
  simp only at p
  rw [show d-2+1=d-1 by omega, show 26-(d-2)=28-d by omega] at p
  exact p

theorem profile (k q h : Nat) (n : k≤57)
    (small : 1064*q ≤ 1513*k) (sum : 2*q = k+27*h)
    (cap : 28*h ≤ k-h + h*(h-1)) :
    h=0 ∨ (h=1 ∧ 29≤k) ∨ (h=2 ∧ 56≤k) := by
  have hh : h=0 ∨ h=1 ∨ h=2 ∨ h=3 := by omega
  rcases hh with e|e|e|e <;> subst h <;> simp_all <;> omega

theorem sharp (k q t excess : Nat) (pos : 1≤k) (n : k≤57)
    (localMin : 19*q ≤ t) (count : t+q=28*k+excess)
    (config : 26≤excess ∨ ∃ h, 2*q=k+27*h ∧ 28*h≤k-h+h*(h-1)) :
    1513*k ≤ 56*t ∧ (1513*k=56*t → k=56 ∧ q=55 ∧ t=1513 ∧ excess=0) := by
  by_cases s : 1064*q ≤ 1513*k
  · rcases config with e|⟨h,hs,hc⟩
    · omega
    · rcases profile k q h n s hs hc with p|p|p <;> omega
  · omega

theorem hubCuts : ∀ x : Fin 27, 2*(27+(x.val+2)) ≤ (x.val+2)*(55-x.val) ∧
    108 ≤ (x.val+2)*(55-x.val) := by decide

theorem witness : 55*55-2*28*27=1513 := by decide


theorem residue (k q t excess : Nat) (pos : 1≤k) (n : k≤57)
    (localMin : 19*q ≤ t) (count : t+q=28*k+excess)
    (config : 26≤excess ∨ ∃ h, 2*q=k+27*h ∧ 28*h≤k-h+h*(h-1))
    (tight : t=27*k+1) : k=2 ∨ k=29 ∨ k=56 := by
  rcases config with e|⟨h,hs,hc⟩
  · omega
  · have hh : h=0 ∨ h=1 ∨ h=2 ∨ h=3 := by omega
    rcases hh with e|e|e|e <;> subst h <;> simp_all <;> omega
end Study361

namespace Study362

inductive Totals : Nat → Nat → Nat → Nat → Prop where
| nil : Totals 0 0 0 0
| add {r m q t k a b : Nat} (prev : Totals r m q t)
   (support : 2≤k) (edge : 19*a≤b) (weight : 27*k+1≤b)
   (tight : b=27*k+1 → k%27=2) :
   Totals (r+1) (m+k) (q+a) (t+b)

theorem sumBounds {r m q t : Nat} (h : Totals r m q t) :
    2*r ≤ m ∧ 19*q ≤ t ∧ 27*m+r ≤ t ∧
    (t=27*m+r → m%27=(2*r)%27) := by
  induction h with
  | nil => decide
  | @add r m q t k a b _ s d w f ih =>
    obtain ⟨u,v,z,l⟩ := ih
    refine ⟨by omega,by omega,by omega,?_⟩
    intro e
    have j := f (by omega)
    have g := l (by omega)
    omega

theorem projectRank (r m w s d D : Nat) (direct : 2*r≤D)
    (loss : D+2*w≤d+2*(m+r)) (positive : 2≤d) (iso : d≤2*s) :
    1≤s ∧ w≤m+s ∧ (s=1 → d=2) := by omega

theorem twoWords (w s a b c : Nat) (a0 : 58≤a) (b0 : 58≤b) (c0 : 58≤c)
    (count : a+b+c+2*s≤2*w+4) : 85+s≤w := by omega

theorem smallCase {r m q t : Nat} (h : Totals r m q t)
    (w s d : Nat) (n : 4≤r) (nonzero : 1≤s) (size : w≤m+s)
    (rank : s=1 → d=2) (distance : 58≤w)
    (double : 2≤s → 85+s≤w) (low : t≤2299) :
    s=1 ∧ d=2 ∧ 57≤m ∧ m≤84 ∧ w≤85 ∧ q≤121 ∧ 1543≤t := by
  obtain ⟨_,e,k,p⟩ := sumBounds h
  have u : m≤84 := by
    by_cases b : m≤84
    · exact b
    · have y := p (by omega)
      rw [show m=85 by omega, show r=4 by omega] at y
      contradiction
  have l : s=1 := by
    by_cases f : 2≤s
    · have := double f
      omega
    · omega
  have := rank l
  omega

theorem liftParity (edge i j : Bool) :
    (edge ^^ i ^^ j) = (edge ^^ j ^^ i) := by
  cases edge <;> cases i <;> cases j <;> decide
end Study362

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
end Study363

namespace Joint

-- A sequence of local profiles. These are the hypotheses from the
-- switching and double-counting arguments, before the numerical bounds.
inductive Profiles : Nat → Nat → Nat → Nat → Prop where
| empty : Profiles 0 0 0 0
| next {r m q t k a b e : Nat} (prev : Profiles r m q t)
    (kp : 2≤k) (kn : k≤57) (mincut : 19*a≤b)
    (count : b+a=28*k+e)
    (degrees : 26≤e ∨ ∃ h, 2*a=k+27*h ∧ 28*h≤k-h+h*(h-1)) :
    Profiles (r+1) (m+k) (q+a) (t+b)

theorem aggregate {r m q t : Nat} (p : Profiles r m q t) :
    Study362.Totals r m q t := by
  induction p with
  | empty => exact Study362.Totals.nil
  | @next r m q t k a b e _ kp kn hc cnt deg ih =>
    have le := (Study361.sharp k a b e (by omega) kn hc cnt deg).1
    apply Study362.Totals.add ih kp hc (by omega)
    intro eq
    rcases Study361.residue k a b e (by omega) kn hc cnt deg eq with h|h|h <;> rw [h] <;> decide

-- Hub data before applying the numerical upper bound on m.
def LocalGeometry (a r : Nat) : Prop :=
   (∃ b c f n : Nat, a=b+c ∧ b≤28 ∧ c≤28 ∧ f≤a+2 ∧ n=b+1 ∧
     (0<n → n<57 → n+56≤f)) ∨
   (∃ u v x : Nat, a=u+v+x ∧ v≤1 ∧ (0<u → 56+u≤a) ∧ x≤r)

-- No target T or upper bound on it occurs in these rank-two conditions.
def PlaneGeometry (w q r : Nat) : Prop :=
   ∃ a h e : Nat, w=a+h ∧ w≤3*a ∧ h%2=0 ∧ 0<h ∧ a*h≤3*q ∧
     2*e≤2*a+h*(h-1) ∧ a*h≤q+e ∧ (h=2 → LocalGeometry a r)

theorem totalLower {r m q t w s d D : Nat} (p : Profiles r m q t)
    (roots : 4≤r) (direct : 2*r≤D) (loss : D+2*w≤d+2*(m+r))
    (positive : 2≤d) (iso : d≤2*s) (wt : 58≤w)
    (plane : 2≤s → ∃ a b c : Nat, 58≤a ∧ 58≤b ∧ 58≤c ∧ a+b+c+2*s≤2*w+4)
    (geometry : d=2 → PlaneGeometry w q r) : 2300≤t := by
  have h := aggregate p
  obtain ⟨ns,sz,rd⟩ := Study362.projectRank r m w s d D direct loss positive iso
  have double : 2≤s → 85+s≤w := by
    intro hs
    obtain ⟨a,b,c,u,v,y,z⟩ := plane hs
    exact Study362.twoWords w s a b c u v y z
  apply Study363.finalBound
  intro low
  obtain ⟨_,d2,_,mmax,_,qmax,_⟩ := Study362.smallCase h w s d roots ns sz rd wt double low
  obtain ⟨a,k,e,wk,wa,ke,kp,x,y,z,hg⟩ := geometry d2
  refine ⟨a,k,w,q,e,wt,wk,wa,ke,kp,x,qmax,y,z,?_⟩
  intro two
  rcases hg two with adj|⟨u,v,i,o1,o2,o3,o4⟩
  · exact Or.inl adj
  · exact Or.inr ⟨u,v,i,r,m,o1,o2,o3,o4,(Study362.sumBounds h).1,mmax⟩

#print axioms aggregate
#print axioms totalLower
end Joint
