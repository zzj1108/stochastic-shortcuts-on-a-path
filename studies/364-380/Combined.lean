import Std

namespace Study375

theorem one (k q h d e : Nat) (kn : k≤57) (d1 : 2≤d) (en : e≤24)
    (l : 19*q≤27*k+e) (s : 2*q+1=k+27*h+d)
    (c : 28*h+d+h+1≤k+h*(h+1)) (p : k+26≤e+q) : False := by
  have t : h=0 ∨ h=1 ∨ h=2 ∨ h=3 := by omega
  rcases t with a|a|a|a <;> subst h <;> simp_all <;> omega

theorem two (k q e : Nat) (kn : k≤57) (en : e≤24)
    (l : 19*q≤27*k+e) (p : k+52≤e+q) : False := by omega

theorem pure (k q h : Nat) (kp : 2≤k) (kn : k≤57)
    (l : 19*q≤27*k+24) (s : 2*q=k+27*h) (c : 29*h≤k+h*(h-1)) :
    h≤2 ∧ 27*h+2≤k ∧ (h=2 → k=56) := by
  have t : h=0 ∨ h=1 ∨ h=2 ∨ h=3 := by omega
  rcases t with a|a|a|a <;> subst h <;> simp_all <;> omega

theorem budget (m r q t : Nat) (rank : 4≤r) (l : 27*m+r≤t)
    (e : 19*q≤t) (v : t≤3020) : m≤111 ∧ q≤158 ∧ (110≤m → r≤50) := by omega

theorem stars (h r t : Nat) (a : 4≤r) (b : 27*h+2*r≤111)
    (c : 2*t+27*h=55*111) (e : t≤3020) : h=3 ∧ t=3012 := by omega
end Study375

namespace Study376

def lengthBound : Nat → Nat → Nat
| 0, _ => 0
| n+1,d => d+lengthBound n ((d+1)/2)

theorem residual (a b x : Nat) (first : a≤b+x) (second : a≤a-b+x)
    (small : b≤a) : (a+1)/2≤x := by omega

theorem terms : lengthBound 2 58=87 ∧ lengthBound 4 58=110 ∧
   lengthBound 5 58=114 ∧ lengthBound 6 58=116 ∧ lengthBound 2 56=84 := by decide

theorem shorten (s w : Nat) (l : 6≤s)
    (cut : lengthBound 6 58+(s-6)≤w) : s+110≤w := by
  rw [show lengthBound 6 58=116 by decide] at cut
  omega

theorem neighborhood (s w d : Nat) (a : 2≤s) (b : s≤5) (c : w≤111+s)
    (dim : s≤d+1) (one : 1≤d → 56+57≤w) (two : 2≤d → 84+57≤w)
    (lost : d<s → 56+58≤w) : False := by
  by_cases t : 2≤d
  · have := two t; omega
  · have := lost (by omega)
    have := one (by omega)
    omega

theorem mixed (a b : Nat) (high : 3≤a) (rest : 56≤b) (size : a+b≤58) :
    False := by omega
end Study376

namespace Study377

theorem annihilator {V U : Type} (K : V → V) (R : V → U) (z : V) (o : U)
    (add : V → V → V) (P : U → V)
    (lin : ∀ x y, K (add x y)=add (K x) (K y))
    (unit : ∀ u, add z u=u) (orth : ∀ y, R (K (P y))=o)
    (x : V) (u : U) (a : K x=z) : R (K (add x (P u)))=o := by
  rw [lin,a,unit,orth]

theorem light (w h : Nat) (n : 87≤w) (c : 2*w+8*h≤538) :
    h≤45 ∧ 13≤58-h := by omega

theorem short (s a : Nat) (b : s≤5) (c : a≤8*(s+1)) (d : a=0 ∨ 58≤a) :
    a=0 := by omega

theorem evaluation {V I : Type} (phi : I → V) (F : V → I → Bool)
    (M : I → I → Bool) (x : I) (u : V → Bool)
    (col : ∀ i, M x i=F (phi i) x) (dual : ∀ v, F v x=u v) (i : I) :
    M x i=u (phi i) := by rw [col,dual]

theorem touched (h t w : Nat) (b : h≤45) (n : 87≤w)
    (count : 2*w+8*h+t*(48-h)≤538)
    (part : t≤h) (miss : t<h → 10≤t) : h=t ∧ h≤9 := by
  have l : t≤9 := by
    by_cases k : 10≤t
    · have := Nat.mul_le_mul_right (48-h) k
      omega
    · omega
  have p : ¬ t<h := fun x => (by have := miss x; omega)
  omega
end Study377

namespace Study378

theorem budget (q m x : Nat) (a : q≤158) (b : m≤111) (c : x≤m) :
    2*(q+x)≤538 := by omega

theorem two (h q : Nat) (c : 2≤h) (d : h≤9)
    (u : h*(57-h)≤q) (small : q≤158) : h=2 := by
  have v : ∀ x : Fin 7, 162≤(x.val+3)*(54-x.val) := by decide
  by_cases g : 3≤h
  · have k := v ⟨h-3,by omega⟩
    simp only at k
    rw [show h-3+3=h by omega,show 54-(h-3)=57-h by omega] at k
    omega
  · omega

theorem expansion (a b c d x y e : Bool) :
    (((a ^^ b) && (y ^^ (e && d))) ^^ ((x ^^ (e && b)) && (c ^^ d))) =
    (((a ^^ b) && y) ^^ (x && (c ^^ d)) ^^ (e && ((a && d) ^^ (b && c)))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> cases y <;> cases e <;> decide

theorem smallRank (s d : Nat) (l : 2≤d) (p : d≤2*s)
    (u : 2≤s → d≤2) : d=2 := by
  by_cases k : 2≤s
  · have := u k; omega
  · omega
end Study378

namespace Study379

theorem budget (s w m r a d b j delta : Nat)
    (lo : s+110≤w) (hi : m≤111) (size : w+j=m+r)
    (d0 : 2*r≤a) (loss : a+delta≤d+2*j) (u : d≤2*b) (v : b≤s) :
    110≤m ∧ delta≤2 ∧ s≤b+1 ∧ w≤s+111 ∧
    (m=110 → delta=0 ∧ b=s ∧ a=2*r ∧ w=s+110) := by omega

theorem bigStar (s w b t delta : Nat)
    (dim : 6≤s) (size : w≤s+111) (low : s≤b+1)
    (damage : t≤delta+1) (small : delta≤2)
    (distance : 110+(b-5)+27≤w+t) : False := by omega

theorem triple (s w : Nat) (dim : 6≤s) (size : w=s+110)
    (distance : 114+(s-6)+3≤w) : False := by omega

theorem last (r m t : Nat) (eq : m=110) (n : r≤50)
    (count : 51*(m-r)≤t) (small : t≤3020) : False := by omega
end Study379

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
end Study380

namespace Joint380

-- The clauses here express the geometric inputs, not the final bound.
-- The small-space case records the consequences of a vertex cover.
structure LightData (w s q d : Nat) where
  h : Nat
  t : Nat
  basic : 2*w+8*h≤538
  touched : 2*w+8*h+t*(48-h)≤538
  part : t≤h
  miss : t<h → 10≤t
  enough : 2≤h
  -- If a full open neighborhood occurs, projection has this rank profile.
  full : Prop
  projection : full → ∃ u : Nat, s≤u+1 ∧ (1≤u → 56+57≤w) ∧
        (2≤u → 84+57≤w) ∧ (u<s → 56+58≤w)
  outside : ¬full → h=t → h*(57-h)≤q
  two : h=2 → d≤2

theorem low {w s q d : Nat} (lo : 87≤w) (sz : w≤111+s)
    (l : 2≤s) (u : s≤5) (b : q≤158) (D : LightData w s q d) : d≤2 := by
  have nf : ¬ D.full := by
    intro k
    obtain ⟨i,dim,c,f,g⟩ := D.projection k
    exact Study376.neighborhood s w i l u sz dim c f g
  have lim := (Study377.light w D.h lo D.basic).1
  obtain ⟨e,cap⟩ := Study377.touched D.h D.t w lim lo D.touched D.part D.miss
  exact D.two (Study378.two D.h q D.enough cap (D.outside nf e) b)

structure MergeData (w s m r d t : Nat) where
  a : Nat
  b : Nat
  j : Nat
  delta : Nat
  projection : w+j=m+r
  direct : 2*r≤a
  loss : a+delta≤d+2*j
  sub : d≤2*b
  dim : b≤s
  cut : 6≤s → Study376.lengthBound 6 58+(s-6)≤w
  -- Counting inputs for the surviving 27-leaf group.
  profile : m=111 → ∃ h : Nat, 27*h+2*r≤111 ∧ 2*t+27*h=55*111
  leaves : 6≤s → m=111 → ∀ h : Nat, 27*h+2*r≤111 → 2*t+27*h=55*111 →
    h=3 → ∃ x : Nat, x≤delta+1 ∧ 110+(b-5)+27≤w+x
  -- At equality either a repeated triple survives or all blocks are small.
  blocks : 6≤s → m=110 → delta=0 → b=s → a=2*r →
    114+(s-6)+3≤w ∨ 51*(m-r)≤t

theorem high {w s m r d t : Nat} (size : m≤111) (nr : 4≤r)
    (few : 110≤m → r≤50) (limit : t≤3020)
    (D : MergeData w s m r d t) : s≤5 := by
  by_cases h : 6≤s
  · have wt := Study376.shorten s w h (D.cut h)
    obtain ⟨mm,del,bb,ww,sat⟩ := Study379.budget s w m r D.a d D.b D.j D.delta
       wt size D.projection D.direct D.loss D.sub D.dim
    by_cases e : m=111
    · obtain ⟨z,z1,z2⟩ := D.profile e
      have kk := (Study375.stars z r t nr z1 z2 limit).1
      obtain ⟨x,p,c⟩ := D.leaves h e z z1 z2 kk
      exact (Study379.bigStar s w D.b x D.delta h ww bb p del c).elim
    · have y : m=110 := by omega
      obtain ⟨a,b,c,v⟩ := sat y
      rcases D.blocks h y a b c with u|u
      · exact (Study379.triple s w h v u).elim
      · exact (Study379.last r m t y (few mm) u limit).elim
  · omega

theorem total {w s m q r d t : Nat} (even : t%2=0) (nr : 4≤r)
    (points : 2*r≤m) (charge : 27*m+r≤t) (edges : 19*q≤t)
    (ws : w≤m+s) (nonzero : 58≤w) (minimum : 2≤s → 87≤w)
    (rankLo : 2≤d) (rankHi : d≤2*s)
    (glue : t≤3020 → MergeData w s m r d t)
    (light : t≤3020 → 2≤s → s≤5 → LightData w s q d)
    (geom : t≤3020 → d=2 → Study380.RankTwo w q r) : 3022≤t := by
  apply Study380.finalBound t even
  intro k
  obtain ⟨size,b,few⟩ := Study375.budget m r q t nr charge edges k
  have sm := high size nr few k (glue k)
  have d2 := Study378.smallRank s d rankLo rankHi
     (fun g => low (minimum g) (by omega) g sm b (light k g sm))
  exact ⟨w,q,r,m,nonzero,edges,points,charge,geom k d2⟩

#print axioms low
#print axioms high
#print axioms total
end Joint380
