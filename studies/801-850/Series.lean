import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S801
def pairs (L : List Nat) := (L.map (fun n => n/2)).sum
def bits (L : List Nat) := (L.map (fun n => n%2)).sum
theorem splitCounts (L : List Nat) : L.sum=bits L+2*pairs L := by
  induction L with
  | nil => decide
  | cons n l ih =>
    simp only [bits,pairs,List.map_cons,List.sum_cons] at ih ⊢
    omega
theorem cut (L : List Nat) (f F b z : Nat) (a : L.sum=2*f)
    (h : f ≤ F) (t : b ≤ bits L+z) :
    bits L%2=0 ∧ b+2*pairs L ≤ 2*F+z := by
  have q := splitCounts L
  omega
end S801
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S802
def mask (i : Fin 10) : Nat := [3,5,9,17,6,10,18,12,20,24][i.val]!
def meet (i j : Fin 10) := mask i &&& mask j
theorem star : ∀ i j : Fin 10, i ≠ j → meet i j ≠ 0 →
    meet i j = 1 ∨ meet i j = 2 ∨ meet i j = 4 ∨
      meet i j = 8 ∨ meet i j = 16 := by decide +kernel
theorem splitThree : ∀ i j k : Fin 10,
    i ≠ j → i ≠ k → j ≠ k → meet i j ≠ 0 → meet i k ≠ 0 → meet j k ≠ 0 →
    ((meet i j &&& mask k) = 0 ↔
      (List.finRange 10).any (fun a => meet a i == 0 && meet a j == 0 && meet a k == 0) = true) := by decide +kernel
end S802
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S803
def bit (m i : Nat) := m/2^i%2
def boundary (m : Nat) := (if bit m 0=1 then 7 else 0) ^^^
    (if bit m 1=1 then 25 else 0) ^^^ (if bit m 2=1 then 42 else 0) ^^^
    (if bit m 3=1 then 52 else 0)
def weight (m : Nat) := bit m 0+bit m 1+bit m 2+bit m 3+bit m 4+bit m 5
def fee (q m : Nat) := weight m+weight (q ^^^ boundary m)
theorem complements : ∀ i : Fin 16,
    boundary i.val=boundary (15-i.val) ∧
    weight i.val+weight (15-i.val)=4 := by decide +kernel
theorem price : ∀ i : Fin 64, ∀ j : Fin 16,
    fee i.val j.val%2=weight i.val%2 ∧
    (2 < weight j.val → fee i.val (15-j.val)+2 ≤ fee i.val j.val) := by decide +kernel
end S803
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S804
theorem restore (x i r : Nat) (a : r%2=(x+i)%2) :
    (i+r)%2=x%2 := by omega
theorem apex (q f r : Nat) (a : q%2=0) (b : r%2=(q+2*f)%2) :
    r%2=0 := by omega
theorem count : 3250=10+10*(57-3)+2700 := by decide
theorem optimal (c i r t : Nat) (a : c ≤ i+r) (b : i+r ≤ t)
    (h : t ≤ c) : c=t ∧ i+r=c := by omega
end S804
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S805
def localOK (i x : Nat) := i ≤ 4 ∧ 6 ≤ x+i*(4-i)
theorem point (i x : Nat) (h : localOK i x) :
    2 ≤ x ∧ 4 ≤ i+x ∧ (i+x=4 → i=1 ∨ i=2) := by
  unfold localOK at h
  have u : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases u with a|a|a|a|a <;> subst i <;> simp at h <;> omega
theorem add (L : List (Nat × Nat)) (h : ∀ p ∈ L, localOK p.1 p.2) :
    2*L.length ≤ (L.map Prod.snd).sum ∧
    4*L.length ≤ (L.map Prod.fst).sum+(L.map Prod.snd).sum := by
  induction L with
  | nil => decide
  | cons x xs ih =>
    have t := point _ _ (h x (by simp))
    have a := ih (fun p q => h p (by simp [q]))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega
end S805
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S806
theorem count : (4+2*3)^5=100000 ∧ (4+3)^5=16807 := by decide
theorem profile (h m : Nat) (p : h+m=5) :
    3*h+2*m=10+h ∧ h+2*m=10-h ∧
    3*h+2*m+(h+2*m)=20 := by omega
end S806
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S807
theorem uniqueUse (a b l : Nat) (h : a+b=l) (u : l ≤ a) :
    b=0 ∧ l=a := by omega
theorem cap (r c : Nat) (h : 3*c ≤ r) (u : r ≤ 15) :
    c ≤ 5 ∧ (c=5 → r=15) := by omega
theorem exclude : 30-6-3=21 ∧ 10*(7-3)=40 := by decide
end S807
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S808
theorem limit (c e a : Nat) (h : 3*c ≤ e) (u : e ≤ 15)
    (p : c=5 → e=15 → 2*a=5) : c ≤ 4 := by omega
theorem returns : ∀ a : Fin 6, a.val*2 ≠ 5 := by decide
end S808
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S809
theorem lengths (L : List Nat) (p : ∀ i ∈ L, 3 ≤ i) :
    3*L.length ≤ L.sum := by
  induction L with
  | nil => decide
  | cons a l ih =>
    have x := p a (by simp)
    have y := ih (fun i h => p i (by simp [h]))
    simp only [List.length_cons,List.sum_cons]
    omega
theorem equal (n e : Nat) (h : 3*n ≤ e) (p : 4 ≤ n) (q : e ≤ 12) :
    n=4 ∧ e=12 := by omega
end S809
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S810
theorem apices : 3240-4*54=3024 ∧ 4 ≤ 2700 := by decide
theorem partitions :
    2700+7*2700*2699+6*2700*2699*2698+2700*2699*2698*2697=2700^4 := by decide
end S810
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S811
theorem toggle (a b : Bool) : ((a ^^ b) ^^ b)=a := by
  cases a <;> cases b <;> decide
theorem transfer (h m z F P : Nat) (a : h ≤ m+z) (b : m ≤ h+z)
    (c : z ≤ 20*P) (d : m ≤ F) :
    h ≤ F+20*P ∧ m ≤ h+20*P ∧ h ≤ m+20*P := by omega
end S811
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S812
theorem star (i x r n : Nat) (a : 2 ≤ n) (b : 4 ≤ i+n)
    (c : n ≤ x+r) : 4 ≤ i+x+r ∧ 2 ≤ x+r := by omega
theorem sumFive (L : List Nat) (c : Nat) (p : ∀ a ∈ L, c ≤ a) :
    c*L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons i t ih =>
    have a := p i (by simp)
    have b := ih (fun j m => p j (by simp [m]))
    simp only [List.length_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
    omega
end S812
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S813
theorem packing (n r I a b c d F : Nat) (p : I+a+b+c+d=F)
    (q : 20*n ≤ r+I+b+2*c+3*d) :
    20*n+2*I+3*a+2*b+c ≤ r+3*F ∧ (c+d=0 → 20*n ≤ r+F) := by omega
theorem ceilThird (F : Nat) (a : F%2=0) (p : 20 ≤ 3*F) : 8 ≤ F := by omega
end S813
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S814
theorem close (b : Fin 10 → Prop)
    (a : b 0) (c : b 1) (d : b 2)
    (p : b 0 → b 1 → b 9) (q : b 0 → b 2 → b 8)
    (r : b 1 → b 2 → b 6) (s : b 8 → b 9 → b 0)
    (u : b 0 → b 6 → b 7)
    (v : b 1 → b 8 → b 5)
    (w : b 2 → b 9 → b 4)
    (x : b 4 → b 5 → b 3) :
    b 3 ∧ b 4 ∧ b 5 ∧ b 7 ∧ b 8 ∧ b 9 ∧ b 6 := by
  have h := p a c
  have k := q a d
  have y := r c d
  exact ⟨x (w d h) (v c k),w d h,v c k,u (s k h) y,k,h,y⟩
end S814
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S815
theorem repeatCost (p : Nat) (a : 2 ≤ p) : p ≤ 2*(p-1) ∧
    2*(p-1) ≤ p*(p-1) := by
  have q := Nat.mul_le_mul_right (p-1) a
  omega
theorem price (P E L B I F J : Nat) (e : E ≤ L) (f : I ≤ F)
    (a : 20*P ≤ 2*E+B+I+3*(F-I)) (b : E ≤ 5*J) :
    20*P+2*I ≤ 2*L+B+3*F ∧ 20*P+2*I ≤ 10*J+B+3*F := by omega
end S815
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S816
theorem contact (q : Nat) (h : q ≠ 1) :
    2*q ≤ q*(q-1)+(if q=2 then 2 else 0) := by
  by_cases c : q ≤ 2
  · have a : q=0 ∨ q=2 := by omega
    rcases a with a|a <;> subst q <;> decide
  · have a := Nat.mul_le_mul_left q (show 2 ≤ q-1 by omega)
    rw [Nat.mul_comm q 2] at a
    omega
theorem twins (u t f I Q E G : Nat)
    (a : Q+E=57*u) (b : G+Q+I+u=u*u)
    (c : 2*E ≤ G+f) (d : f+u ≤ u*t) :
    115*u+I ≤ f+u*u+Q ∧ 116*u+I ≤ u*t+u*u+Q := by omega
end S816
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S817
theorem triangle : ∀ i j : Fin 4, i.val+j.val ≤ 3 →
    i.val*j.val ≤ 2 := by decide +kernel
theorem cap (t k P m J : Nat) (a : 58 ≤ k) (b : t*k ≤ 2*J+m)
    (c : J+10*(t+k) ≤ 10*(P+m)) : 78*t+1160 ≤ 20*(P+m)+m := by
  have h := Nat.mul_le_mul_left t a
  rw [Nat.mul_comm t 58] at h
  omega
end S817
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S818
theorem grid : ∀ u : Fin 142, 102 ≤ u.val →
    u.val*u.val+8546 < 203*u.val := by decide +kernel
theorem heavy (u P m B h I Q t : Nat) (x : 102 ≤ u) (y : u ≤ P+m)
    (b : 29*u ≤ B) (p : B ≤ 30*P+m)
    (a : h+30*u ≤ 30*(P+m)+m) (c : 2*B ≤ I+2*h) (d : Q ≤ 10*u)
    (e : 116*u+I ≤ u*t+u*u+Q) (f : 78*t+1160 ≤ 20*(P+m)+m) :
    142 ≤ P+m := by
  by_cases w : P+m ≤ 141
  · have l : m ≤ 43 := by omega
    have k := Nat.mul_le_mul_left u (show t ≤ 21 by omega)
    rw [Nat.mul_comm u 21] at k
    have r := grid ⟨u, by omega⟩ x
    dsimp only at r
    omega
  · omega
end S818
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S819
theorem force (h p : Bool) (a : (h ^^ p)=true) (b : p=false) :
    h=true := by cases h <;> cases p <;> simp_all
theorem inject (u l b : Nat) (h : l ≤ b)
    (a : 2+2*56+l+b ≤ u) : 114+2*l ≤ u := by omega
end S819
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S820
theorem light (u l N m B : Nat) (x : 114+2*l ≤ u)
    (p : 10*u ≤ 10*N+6*l) (a : 29*u ≤ B+28*l) (b : B+29*m ≤ 30*N)
    (h : 680*u+18048 ≤ 3*(u*u)+300*N+17*m+460*l) :
    142 ≤ N := by
  by_cases n : N ≤ 141
  · have e : u ≤ 152 := by omega
    have f : m ≤ 32 := by omega
    have g := Nat.mul_le_mul_left u e
    rw [Nat.mul_comm u 152] at g
    omega
  · omega
end S820
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S821
theorem charge (v c t b k d : Nat) (a : v ≤ t+b)
    (p : 0 < v → v ≤ 56 → 112 ≤ c) (e : v%2=0) :
    (0 < v → 58 ≤ c → 114 ≤ c+t+b) ∧
    (58 ≤ v → 2*k ≤ c → 2*k+58 ≤ c+t+b) ∧
    (2*k ≤ c → d ≤ t → t=b → 2*(k+d) ≤ c+t+b) := by omega
end S821
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S822
theorem joint (a b c r t k d z m j : Nat)
    (p : a+b+c+j=r+t+56*(k+d)) (u : z ≤ 57)
    (e : 2*(k+d)*z ≤ a) (f : (57-z)*m ≤ b+c) :
    2*(k+d)*z+(57-z)*m+j ≤ r+t+56*(k+d) ∧
    2*(k+d)*z+(57-z)*m ≤ r+t+56*(k+d) := by
  have w : z ≤ 57 ∧ 2*(k+d)*z+(57-z)*m+j ≤ r+t+56*(k+d) := ⟨u,by omega⟩
  omega
end S822
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S823
theorem eliminate (r a b c w h l : Nat) (p : b ≤ c)
    (x : c*l+a*w ≤ r+b*h) (y : (b+c)*h ≤ (b+c)*l+2*(a*w)) :
    (c-b)*(h+l) ≤ 2*r := by
  rw [Nat.sub_mul]
  have u := Nat.mul_le_mul_right (h+l) p
  simp only [Nat.add_mul,Nat.mul_add] at x y u ⊢
  omega
theorem mixing (w h l cap : Nat) (a : w ≤ cap)
    (b : 65*h ≤ 65*l+455*w+w*w) :
    65*h ≤ 65*l+(455+cap)*w := by
  have t := Nat.mul_le_mul_right w a
  rw [Nat.add_mul]
  omega
end S823
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S824
def need (p q b : Nat) :=
  if 57*q ≤ b then 0 else if q ≤ p then 99 else (57*q-b-1)/(q-p)+1
theorem invert (p q b z : Nat) (a : z ≤ 57)
    (h : p*z+q*(57-z) ≤ b) : need p q b ≤ z := by
  rw [Nat.mul_sub,Nat.mul_comm q 57] at h
  have u := Nat.mul_le_mul_left q a
  rw [Nat.mul_comm q 57] at u
  unfold need
  split
  · omega
  · split
    next f =>
      have e := Nat.mul_le_mul_right z f
      omega
    next f =>
      apply Nat.succ_le_of_lt
      apply (Nat.div_lt_iff_lt_mul (show 0 < q-p by omega)).2
      rw [Nat.mul_sub,Nat.mul_comm z q,Nat.mul_comm z p]
      omega
end S824
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S825
def need (p q b : Nat) :=
  if 57*q ≤ b then 0 else if q ≤ p then 99 else (57*q-b-1)/(q-p)+1
def floorZ (k d T : Nat) :=
  max (need (2*k+d) (min 112 (58+k-d)) (2588+56*k))
      (need (2*(k+d)) (min 114 (58+2*k)) (2588+T+56*(k+d)))
def price (k d T : Nat) := k+d*floorZ k d T
def valid (k d : Nat) : Bool :=
  let x := price k d 2588
  let y := price k d 739
  let z := price k d 539
  decide (d ≤ k →
    (d ≤ 4 → 12*d ≤ x ∧ 12*d ≤ y ∧ 12*d ≤ z) ∧
    (6 ≤ d → 14 ≤ x ∧ 840 ≤ 10*x+50*d ∧
      28 ≤ y ∧ 610 ≤ 10*y+24*d ∧ 32 ≤ z ∧ 540 ≤ 10*z+9*d))
theorem grid : ∀ i : Fin 41, ∀ j : Fin 28,
    valid (2*i.val+2) (2*j.val+2)=true := by decide +kernel
end S825
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S826
theorem reduce (R T w h l : Nat) (a : R ≤ 2588) (b : T=h+l)
    (u : 65*h ≤ 65*l+455*w+w*w) (v : T ≤ R)
    (p : T ≤ 2588 → 14*w ≤ R ∧ 120*l+840*w ≤ 10*R+50*h)
    (q : T ≤ 739 → 28*w ≤ R ∧ 120*l+610*w ≤ 10*R+24*h)
    (r : T ≤ 539 → 32*w ≤ R ∧ 120*l+540*w ≤ 10*R+9*h) :
    T ≤ 739 ∧ T ≤ 539 ∧ T ≤ 466 := by
  obtain ⟨_,p1⟩ := p (by omega)
  have x := Nat.mul_le_mul_right w (show w ≤ 184 by omega)
  have m : T ≤ 739 := by omega
  obtain ⟨_,p2⟩ := q m
  have y := Nat.mul_le_mul_right w (show w ≤ 92 by omega)
  have n : T ≤ 539 := by omega
  obtain ⟨_,p3⟩ := r n
  have z := Nat.mul_le_mul_right w (show w ≤ 80 by omega)
  omega
end S826
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S827
def need (p q b : Nat) :=
  if 57*q ≤ b then 0 else if q ≤ p then 99 else (57*q-b-1)/(q-p)+1
def floorZ (k d T : Nat) :=
  max (need (2*k+d) (min 112 (58+k-d)) (2588+56*k))
      (need (2*(k+d)) (min 114 (58+2*k)) (2588+T+56*(k+d)))
def f (z : Nat) := z+1-z%2
theorem costs : ∀ i j : Fin 30,
    let k := 2*i.val+2
    let d := 2*j.val+2
    let z := floorZ k d 466
    d ≤ k → k+d < 62 → k+2 ≤ z+d ∧ 24 ≤ 2*z+d ∧ 26 ≤ 2*f z+d := by
  decide +kernel
theorem mono (x y : Nat) (p : x ≤ y) : f x ≤ f y := by unfold f; omega
theorem cover (k d z a b r : Nat) (x : k+2 ≤ z+d) (y : a+2 ≤ r+b)
    (p : z+b ≤ a+1) (q : r+d ≤ k+1) : False := by omega
end S827
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S828
theorem count (i j r w a u : Nat) (p : a*w ≤ 2*i+j)
    (q : u=2*(i+j+r)) (h : 2*i+w ≤ w*w) :
    a*w ≤ u ∧ (2*a+1)*w ≤ u+w*w := by
  rw [Nat.add_mul,Nat.mul_assoc, Nat.one_mul]
  omega
theorem caps : ∀ i : Fin 50,
    let w := i.val
    (125*w ≤ 3054+w*w → w ≤ 33) ∧
    (129*w ≤ 2910+w*w → w ≤ 29) := by decide +kernel
end S828
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S829
theorem exterior (L w g e S Z F R J : Nat)
    (a : L+J+w ≤ w*w) (b : 10*g ≤ J+25*w)
    (c : 23*e ≤ 2*Z+L) (d : 25*e ≤ 2*F+L)
    (h : g+F ≤ S) (i : S+e+Z ≤ R) (j : 62*w ≤ S+g+e) :
    L+10*g ≤ w*w+24*w ∧ 25*e+g ≤ R+L ∧
    23*e+124*w ≤ 2*R+2*g+L := by omega
end S829
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S830
theorem test : ∀ i : Fin 34,
    let w := i.val
    let M := w*w+24*w
    5176+2*M+3*(M/10) < 25*323 ∨
    10352+2*M+7*(M/10) < 23*323+248*w := by decide +kernel
theorem bound (w g e L R T : Nat) (p : w ≤ 33) (q : R ≤ 2588)
    (a : T=g+2*e) (b : L+10*g ≤ w*w+24*w)
    (c : 25*e+g ≤ R+L) (d : 23*e+124*w ≤ 2*R+2*g+L) :
    T ≤ 322 ∧ R+T ≤ 2910 := by
  have v := test ⟨w,by omega⟩
  change 5176+2*(w*w+24*w)+3*((w*w+24*w)/10) < 25*323 ∨
    10352+2*(w*w+24*w)+7*((w*w+24*w)/10) < 23*323+248*w at v
  omega
end S830
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S831
theorem zeroPrice (k d : Nat) (h : d ≤ k) :
    min (2*(k+d)) 114 ≤ 2*k+58 := by omega
theorem low : ∀ i j : Fin 57, let k := i.val
    let r := j.val
    r+1 ≤ k → 2914+56*k ≤ 114*(57-r)+2*k*r := by decide +kernel
theorem high (k : Nat) (a : k ≤ 62) :
    2910+56*k < 57*114 := by omega
end S831
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S832
theorem dichotomy (B w b P m d L : Nat) (e : B%2=0)
    (s : 0 < B → B < 1660 → 30 ≤ w)
    (r : 2*B ≤ 2588 → B < 1660 → w ≤ 29)
    (a : B ≤ b) (u : B ≤ 30*P+m) (v : B=0 → 2229 ≤ b)
    (z : 30*P+d=b+L) :
    (B=0 ∨ 1296 ≤ B ∧ 1296 ≤ 30*P+m) ∧
    1296+L ≤ 30*P+d := by omega
end S832
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S833
theorem localCost (p h c i : Nat) (x : h ≤ 1) (y : c=p+i) :
    p ≤ c+1-h := by omega
theorem stability (B r P d m E b L : Nat)
    (a : 1296 ≤ B) (c : 30*P+d=1296+r) (u : E+B ≤ 30*P+d)
    (v : B ≤ 30*P+m) (w : m ≤ d) (x : B ≤ b) (y : b+L=30*P+d) :
    E ≤ r ∧ d-m ≤ r ∧ L+(b-B) ≤ r ∧
    (r=0 → B=1296 ∧ d=m ∧ d%30=6 ∧ P ≤ 43) := by omega
end S833
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S834
theorem large : ∀ i : Fin 1626, let u := i.val
    62 ≤ u → 3*3389+u*u < 226*u ∨ 65*3389+u*u < 3250*u := by decide +kernel
theorem partitionCounts (a b Q I : Nat) (x : 3*a+4*b=60)
    (y : I=60+2*a) (z : Q+I=57*60) :
    a%4=0 ∧ 3320 ≤ Q ∧ Q+2*a=3360 := by omega
end S834
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S835
theorem rows (a b B s n : Nat) (p : B ≤ 1666)
    (q : 3*a+4*b=60) (r : B+a=1680+s)
    (t : 54*n ≤ 232*s) (v : b=0 → 54*n ≤ 116*s) :
    ((a=16 ∧ b=3 ∧ s ≤ 2) ∨ (a=20 ∧ b=0 ∧ s ≤ 6)) ∧ n ≤ 12 := by omega
theorem partner (s n k : Nat) (a : s ≤ 6) (b : n ≤ 12)
    (c : k ≤ 4+2*s) (f : 2 < s → k ≤ 2+2*s) (d : 27+1 ≤ n+k) : False := by omega
end S835
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S836
theorem dense (B s f d y clean : Nat) (a : 1660 ≤ B)
    (b : s ≤ 6) (c : B ≤ f+2*s) (e : d+2*f=3600)
    (g : 1654 ≤ y) (h : y ≤ clean+116*s)
    (i : 46*clean ≤ 57*d) : False := by omega
end S836
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S837
theorem bias (f B c a s t : Nat) (p : B=1624+s)
    (q : 2*a+c ≤ 2*s) (r : 3248 ≤ t+2*f+c)
    (u : 4*f+c ≤ 3*B+a) :
    3248 ≤ 4*t+8*s+c ∧ 3248 ≤ 4*t+10*s := by omega
end S837
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S838
theorem marks (a n s J : Nat) (x : s ≤ 87) (b : 56*n ≤ 116*s)
    (c : J ≤ a*a+20*a) (d : 441*(a*a) ≤ n*J) : a ≤ 13 := by
  have u := Nat.mul_le_mul_right J (show n ≤ 180 by omega)
  apply Classical.byContradiction
  intro h
  have v := Nat.mul_le_mul_right a (show 14 ≤ a by omega)
  omega
end S838
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S839
theorem shortCut (B s t a x y z : Nat) (p : B=1624+s)
    (q : 3248 ≤ 4*t+10*s) (r : s ≤ 87 → a ≤ 14)
    (u : t ≤ 2*a+x+y+z) (v : x ≤ 2*s) (w : y ≤ 2*s)
    (h : 2*z ≤ 5*s) : 1712 ≤ B := by omega
end S839
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S840
theorem casesBound (u B m F : Nat) (p : 58 ≤ u) (e : u%2=0) (b : B%2=0)
    (x : u=58 → 1712 ≤ B ∧ 1624 ≤ m)
    (y : u=60 → 1668 ≤ B ∧ 1660 ≤ m)
    (z : 62 ≤ u → 3390 ≤ 2*B ∧ 3390 ≤ 2*m)
    (q : m ≤ 3*F) (r : F%2=0) :
    1668 ≤ B ∧ 1624 ≤ m ∧ (B < 1696 → u=60) ∧
    (m=B → 556 ≤ F ∧ (u=58 → 572 ≤ F) ∧ (62 ≤ u → 566 ≤ F)) := by omega
end S840
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S841
theorem path (u v l j : Nat) (a : 165 ≤ v)
    (p : (166 ≤ u ∧ l+v ≤ u+3) ∨
      (j+v ≤ u ∧ l+v ≤ u+2+j)) :
    l+328 ≤ 2*u := by omega
end S841
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S842
theorem medium (u l N : Nat) (p : 165 ≤ u) (q : u ≤ 259)
    (r : 10*u ≤ 10*N+6*l)
    (a : u ≤ 220 → l=0 ∨ 114+2*l ≤ u ∨ l+328 ≤ 2*u ∨
      (218 ≤ u ∧ l+105 ≤ u))
    (b : 221 ≤ u → l+101 ≤ u) : 142 ≤ N := by omega
end S842
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S843
theorem gap : ∀ i : Fin 24, let k := 6+2*i.val
    319 ≤ 1+k*(59-k) := by decide +kernel
theorem heavy (u w h N : Nat) (p : u ≤ 318)
    (r : 7 ≤ w → 357 ≤ u) (b : w ≤ 29 → 55 ≤ h)
    (c : 4*u+5*h ≤ 10*N) :
    w ≤ 6 ∧ 55 ≤ h ∧ (287 ≤ u → 142 ≤ N) := by omega
end S843
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S844
theorem light (k : Nat) (p : 0 < k) (q : k%2=0)
    (r : k ≤ 5-3 ∨ k/2 ≤ 1) : k=2 := by omega
theorem cycle (u w : Nat) (a : u ≤ 286) (b : 6 ≤ w → 309 ≤ u)
    (c : 5 ≤ w) (d : w=5 → 5*56 ≤ u+5) :
    w=5 ∧ 275 ≤ u := by omega
end S844
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S845
theorem returns (l h j T P m : Nat) (a : 50 ≤ h) (b : 270 ≤ l+h)
    (c : 55*h ≤ j+h*h) (d : 4*l+9*h+T ≤ 10*P+9*m)
    (e : 2*l+j ≤ 6*T+2*m) : 143 ≤ P+m := by
  by_cases q : 55 ≤ h
  · omega
  · have u := Nat.mul_le_mul_right (h-50) (show h ≤ 55 by omega)
    rw [Nat.mul_sub,Nat.mul_sub] at u
    have v := Nat.mul_le_mul_left h a
    have y := Nat.mul_le_mul_left 55 a
    omega
end S845
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S846
theorem iterate (u w : Nat) (p : u ≤ 1410) (q : 12*u ≤ 4230+12*w)
    (a : 409 ≤ u → 1600*w ≤ u*w+56*u)
    (b : 319 ≤ u → u ≤ 408 → w ≤ 8) : u ≤ 360 := by
  by_cases h : 409 ≤ u
  · have c := a h
    have d := Nat.mul_le_mul_right w p
    have e : u ≤ 767 := by omega
    have f := Nat.mul_le_mul_right w e
    omega
  · omega
theorem newSet (u v : Nat) (a : u ≤ 360) (b : 8 ≤ v → 388 ≤ u) :
    v ≤ 7 := by omega
end S846
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S847
def near (x y : Fin 6) : Bool := (x.val+1)%6==y.val || (y.val+1)%6==x.val
theorem opposite : ∀ x y : Fin 6, x ≠ y → near x y=false →
    (∀ z : Fin 6, near x z=true → near y z=false) →
    (x.val+3)%6=y.val := by decide +kernel
theorem code : ∀ i j : Fin 7,
    (∀ q : Fin 7, q ≠ i ↔ q ≠ j) → i=j := by decide +kernel
end S847
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S848
theorem low : ∀ i : Fin 4, let t := i.val
    0 < t → t*(8-2*t) ≤ 6 → (t=1 ∨ t=3) ∧ t*(8-2*t)=6 := by decide +kernel
theorem payment (u w l h T r j P m : Nat)
    (a : 319 ≤ u) (b : w ≤ 7) (c : u=w+l+h)
    (d : 48 ≤ h) (e : r ≤ 7)
    (f : 4*l+9*h+T ≤ 10*P+9*m+3*r+j)
    (g : 6*j ≤ 6*T+2*m) : 1467 ≤ 10*(P+m) := by omega
end S848
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S849
theorem combine (u N : Nat) (a : u < 165 → 142 ≤ N)
    (b : 165 ≤ u → u ≤ 259 → 142 ≤ N)
    (c : 260 ≤ u → u ≤ 286 → 1515 ≤ 10*N ∨ 143 ≤ N)
    (d : 287 ≤ u → u ≤ 318 → 4*u+275 ≤ 10*N)
    (e : 319 ≤ u → 142 ≤ N) : 142 ≤ N := by omega
theorem few (P d m B : Nat) (x : m%2=0) (y : m ≤ d) (z : d ≤ 5)
    (a : B=0 → 2266 ≤ 5*P+2*d)
    (b : 0 < B → m ≤ 4 → 142 ≤ P+m) :
    138 ≤ P ∧ (d=0 → 142 ≤ P) ∧ (B=0 → 452 ≤ P) := by omega
end S849
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S850
theorem alternatives (B m d J C F W : Nat) (p : m=B)
    (a : 0 < B → 1296 ≤ B) (b : B=0 → 2229 ≤ d)
    (x : 3*F=m+2*J) (y : 2*d+2*C ≤ 3*W+m)
    (z : F ≤ W) :
    432 ≤ W ∧
    (0 < B → 432 ≤ F ∧ (F=432 → B=1296 ∧ J=0)) ∧
    (B=0 → 1486 ≤ W ∧ (W=1486 → C=0 ∧ d=2229)) := by omega
theorem pairFree (J n : Nat) (p : J=0) (q : n/2 ≤ J) : n ≤ 1 := by omega
end S850
namespace Bridge
structure Table where
  p : Nat
  delta : Int
  e : Nat
  ledger : (p:Int)+delta+e=1540
def bad (x : Table) : Nat := if x.e=1540 then 0 else 1
def paid (x : Table) : Nat := if x.delta=0 then 0 else 1
def oddFix (x : Table) : Nat := if x.delta%2=0 then 0 else 1
def oddE (x : Table) : Nat := x.e%2
def loss (x : Table) := x.p+paid x-bad x
theorem entry (x : Table) : bad x + loss x = x.p + paid x ∧
    oddE x ≤ bad x ∧ oddE x ≤ x.p + oddFix x ∧
    (oddE x=0 → 2*bad x+oddFix x ≤ x.p+2*paid x) := by
  have e := x.ledger
  unfold loss oddE bad paid oddFix
  split <;> split <;> split <;> omega
def tot (s : List Table) (f : Table → Nat) := (s.map f).sum
theorem aggregate (s : List Table) :
    tot s bad + tot s loss = tot s Table.p + tot s paid ∧
    tot s oddE ≤ tot s bad ∧
    tot s oddE ≤ tot s Table.p + tot s oddFix ∧
    (tot s oddE=0 → 2*tot s bad+tot s oddFix ≤ tot s Table.p+2*tot s paid) := by
  induction s with
  | nil => simp [tot]
  | cons x xs ih =>
    have h := entry x
    simp only [tot,List.map_cons,List.sum_cons] at ih ⊢
    omega
theorem nested (s : List Table) : tot s oddFix ≤ tot s paid := by
  induction s with
  | nil => simp [tot]
  | cons x xs ih =>
    have e : oddFix x ≤ paid x := by unfold oddFix paid; split <;> split <;> omega
    simp only [tot,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem emptyLedger (s : List Table) (p : tot s Table.p=0) :
    tot s oddFix=tot s oddE ∧ tot s paid=tot s bad := by
  induction s with
  | nil => simp [tot]
  | cons x xs ih =>
    simp only [tot,List.map_cons,List.sum_cons] at p ih ⊢
    obtain ⟨i,j⟩ := ih (by omega)
    have e := x.ledger
    unfold oddFix oddE paid bad at *
    split <;> split <;> split <;> omega

structure DirectionData (R : Nat) where
  T : Nat
  w : Nat
  h : Nat
  l : Nat
  a : T=h+l
  b : 65*h ≤ 65*l+455*w+w*w
  c : T ≤ R
  first : T ≤ 2588 → 14*w ≤ R ∧ 120*l+840*w ≤ 10*R+50*h
  second : T ≤ 739 → 28*w ≤ R ∧ 120*l+610*w ≤ 10*R+24*h
  third : T ≤ 539 → 32*w ≤ R ∧ 120*l+540*w ≤ 10*R+9*h
  v : Nat
  g : Nat
  e : Nat
  S : Nat
  Z : Nat
  F : Nat
  L : Nat
  J : Nat
  cut : T=g+2*e
  outside : T ≤ 466 → 62*v ≤ R+T ∧ 125*v ≤ R+T+v*v ∧
    L+J+v ≤ v*v ∧ 10*g ≤ J+25*v ∧ 23*e ≤ 2*Z+L ∧ 25*e ≤ 2*F+L ∧
    g+F ≤ S ∧ S+e+Z ≤ R ∧ 62*v ≤ S+g+e
  cover : R+T ≤ 2910 → ∃ j : Nat, 30 ≤ j ∧ 64*j ≤ R+T ∧ 129*j ≤ R+T+j*j

theorem exclude (R : Nat) (p : R ≤ 2588) (v : DirectionData R) : False := by
  have t := (S826.reduce R v.T v.w v.h v.l p v.a v.b v.c v.first v.second v.third).2.2
  obtain ⟨i,j,a,b,c,d,e,f,g⟩ := v.outside t
  have u : v.v ≤ 33 := (S828.caps ⟨v.v, by omega⟩).1 (by
    change 125*v.v ≤ 3054+v.v*v.v
    omega)
  obtain ⟨r,s,q⟩ := S829.exterior _ _ _ _ _ _ _ _ _ a b c d e f g
  have y := (S830.bound _ _ _ _ _ _ u p v.cut r s q).2
  obtain ⟨w,o,h,k⟩ := v.cover y
  have x : w ≤ 29 := (S828.caps ⟨w,by omega⟩).2 (by
    change 129*w ≤ 2910+w*w
    omega)
  omega

structure Support (N : Nat) where
  u : Nat
  tiny : u < 165 → 142 ≤ N
  medium : 165 ≤ u → u ≤ 259 → 142 ≤ N
  small : 260 ≤ u → u ≤ 286 → 1515 ≤ 10*N ∨ 143 ≤ N
  large : 287 ≤ u → u ≤ 318 → 4*u+275 ≤ 10*N
  last : 319 ≤ u → 142 ≤ N

structure Inputs (s : List Table) (P : Nat) where
  multiplicity : tot s Table.p=30*P
  parity : tot s oddE%2=0
  correctionParity : tot s oddFix%2=0
  low : 0 < tot s oddE → 2*tot s oddE ≤ 2588 → DirectionData (2*tot s oddE)
  zero : tot s oddE=0 → 2229 ≤ tot s bad ∧ 2266 ≤ 5*P+2*tot s paid
  few : 0 < tot s oddE → tot s oddFix ≤ 4 → Support (P+tot s oddFix)

theorem finalBound (s : List Table) (P : Nat) (v : Inputs s P) :
    1296+tot s loss ≤ 30*P+tot s paid ∧
    (0 < tot s oddE → 1296 ≤ tot s oddE ∧ 1296 ≤ 30*P+tot s oddFix) ∧
    (tot s paid ≤ 5 → 138 ≤ P) ∧ (tot s paid=0 → 142 ≤ P) ∧
    (tot s paid=0 → tot s oddE=0 → 454 ≤ P) := by
  have b : 0 < tot s oddE → 1296 ≤ tot s oddE := by
    intro y
    have e := v.parity
    by_cases z : 2*tot s oddE ≤ 2588
    · exact (exclude _ z (v.low y z)).elim
    · omega
  have m : 0 < tot s oddE → tot s oddFix ≤ 4 → 142 ≤ P+tot s oddFix := by
    intro p q
    let t := v.few p q
    exact S849.combine t.u _ t.tiny t.medium t.small t.large t.last
  have r := aggregate s
  have k := v.multiplicity
  have g := v.zero
  have u := nested s
  have e := v.correctionParity
  omega

theorem zeroTest (s : List Table) (v : Inputs s 0) (F W J C : Nat)
    (a : 3*F=tot s oddFix+2*J) (b : 2*tot s paid+2*C ≤ 3*W+tot s oddFix)
    (c : F ≤ W) :
    432 ≤ W ∧
    (0 < tot s oddE → 432 ≤ F ∧ (F=432 → tot s oddE=1296 ∧ J=0)) ∧
    (tot s oddE=0 → 1486 ≤ W ∧ (W=1486 → C=0 ∧ tot s paid=2229)) := by
  have h := emptyLedger s v.multiplicity
  exact S850.alternatives _ _ _ _ _ _ _ h.1
    (fun y => ((finalBound s 0 v).2.1 y).1)
    (fun y => by have r := (v.zero y).1; omega) a b c

#print axioms exclude
#print axioms finalBound
#print axioms zeroTest
end Bridge
