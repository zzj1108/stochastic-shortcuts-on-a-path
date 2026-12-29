import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S701
theorem splitCost (g k l t : Int)
    (h : g*k+(g-l)*(g-2*k) ≤ 2*t) :
    g*g+(g-2*k)*(g-2*l) ≤ 4*t := by
  have e : g*g+(g-2*k)*(g-2*l) = 2*(g*k+(g-l)*(g-2*k)) := by
    have twice : ∀ x : Int, 2*x=x+x := by intro x; omega
    simp only [twice,Int.sub_mul,Int.mul_sub,Int.mul_add,Int.add_mul,Int.mul_comm l g,Int.mul_comm k l, Int.mul_comm k g]
    omega
  omega
theorem cover (g k l t : Int)
    (h : g*k+(g-l)*(g-2*k) ≤ 2*t) (s : 4*t < g*g) :
    g < 2*k ∨ g < 2*l := by
  have e := splitCost g k l t h
  by_cases a : g < 2*k
  · exact Or.inl a
  by_cases b : g < 2*l
  · exact Or.inr b
  have p := Int.mul_nonneg (show 0 ≤ g-2*k by omega) (show 0 ≤ g-2*l by omega)
  omega
end S701
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S702
theorem recover (a b c : Bool) (h : (a ^^ b ^^ c)=false) :
    ((a ^^ b) ^^ (a ^^ c)) = a := by
  cases a <;> cases b <;> cases c <;> simp_all
theorem uniqueWord (g w : Nat) (v : List Bool)
    (dist : v ≠ [] → g ≤ v.length) (outside : v.length ≤ w)
    (small : w < g) : v=[] := by
  cases v with
  | nil => rfl
  | cons x xs =>
    have u := dist (by simp)
    omega
theorem crossing (g w i l : Nat) (a : i ≤ w)
    (b : g ≤ i+l) : g-w ≤ l := by omega
end S702
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S703
theorem short (g w a t : Nat) (p : g < 2*a)
    (q : w*a ≤ 2*t) (r : 4*t < g*g) : w < g := by
  apply Nat.lt_of_not_ge
  intro b
  have z := Nat.mul_le_mul (show g ≤ w by omega) (show g ≤ 2*a by omega)
  rw [Nat.mul_left_comm w] at z
  omega
theorem essential (g w a t u v : Nat) (p : g < 2*a)
    (s : w < g) (r : 4*t < g*g)
    (i : w*a ≤ u) (j : (g-w)*a ≤ v) (h : u+v=2*t) : False := by
  have e : (g-w)*a+w*a=g*a := by rw [← Nat.add_mul]; congr 1; omega
  have z := Nat.mul_le_mul_left g (show g ≤ 2*a by omega)
  rw [Nat.mul_left_comm g] at z
  omega
end S703
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S704
theorem half (g w t : Nat) (s : w ≤ g) (p : 4*t < g*g)
    (h : w*g+2*(w*(g-w)) ≤ 4*t) : 2*w < g := by
  apply Nat.lt_of_not_ge
  intro a
  have x := Nat.mul_le_mul_right (g-w) a
  rw [Nat.mul_assoc] at x
  have y : g*(g-w)+g*w=g*g := by rw [← Nat.mul_add]; congr 1; omega
  rw [Nat.mul_comm g w] at y
  omega
theorem strict (g w v : Nat) (a : w < v) (b : 2*v ≤ g) :
    w*(g-w) < v*(g-v) := by
  have p := Nat.mul_lt_mul_of_pos_left (show w < g-v by omega)
    (show 0 < v-w by omega)
  have e := congrArg (fun x : Nat => x*(g-v)) (show v=w+(v-w) by omega)
  have h := congrArg (fun x : Nat => w*x) (show g-w=(g-v)+(v-w) by omega)
  simp only [Nat.add_mul, Nat.mul_add] at e h
  rw [Nat.mul_comm (v-w) w] at p
  omega
end S704
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S705
theorem chooseDistinct (n : Nat) (sets : Nat → Nat → Prop)
    (supply : ∀ i, i < n → ∀ used : List Nat, used.length ≤ i →
      ∃ x, sets i x ∧ x ∉ used) :
    ∃ a : List Nat, a.Nodup ∧ a.length=n ∧
      (∀ i, i < n → ∃ x, a[n-1-i]? = some x ∧ sets i x) := by
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨u,p,q,r⟩ := ih (fun i h => supply i (by omega))
    obtain ⟨x,v,k⟩ := supply n (by omega) u (by omega)
    refine ⟨x::u,List.nodup_cons.mpr ⟨k,p⟩, by simp [q], ?_⟩
    intro i h
    by_cases b : i=n
    · subst i; exact ⟨x,by simp,v⟩
    obtain ⟨y,s,t⟩ := r i (by omega)
    refine ⟨y,?_,t⟩
    rw [show n+1-1-i=(n-1-i)+1 by omega, List.getElem?_cons_succ]
    exact s
theorem omission (g w v : Nat) (a : 2*w < g) (p : g-w ≤ v) :
    w < v := by omega
end S705
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S706
theorem row (w g r a i c : Nat) (w0 : w ≤ g)
    (h : i+c=g+r) (q : i+a=w) : c=g-w+r+a := by omega
theorem add (xs : List Nat) (b : Nat) :
    (xs.map (fun x => b+x)).sum = xs.length*b+xs.sum := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.map_cons,List.sum_cons,List.length_cons,
      Nat.succ_mul,ih]; omega
theorem coincide (g w s d : Nat) (h : 2*s+2*w < 3*g)
    (u : 2*(g-w)+d ≤ 2*s) (p : d=0 ∨ g ≤ d) : d=0 := by omega
end S706
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S707
theorem point (b k : Nat) (h : b ≤ k) (o : b%2=1)
    (e : k%2=0) : b+1 ≤ k := by omega
theorem budget (w b t c e : Nat)
    (h : w*b ≤ c) (q : w*(b+1) ≤ c+2*e)
    (edges : t=c+e) : w*b+(w+1)/2 ≤ t := by
  rw [Nat.mul_add,Nat.mul_one] at q
  omega
theorem collision (w b t c e : Nat)
    (p : w*b ≤ c) (q : w*(b+1) ≤ c+2*e)
    (edges : t=c+e) (nonempty : 0 < w)
    (recover : c=w*b → e=0) : 2*(w*b)+w < 2*t := by
  rw [Nat.mul_add,Nat.mul_one] at q
  omega
end S707
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S708
theorem layers (r n q rest : Nat) (h : n=1+q+r+rest) :
    n-(r+1)=q+rest ∧ r+1+q ≤ n := by omega
theorem two (q rest : Nat) (h : q+rest=2) (p : q%2=0) :
    (q=0 ∧ rest=2) ∨ (q=2 ∧ rest=0) := by omega
theorem total (n r e high rem : Nat)
    (h : n*(n-r-1)=2*e+rem) (q : 8*high ≤ rem) :
    2*e+8*high ≤ n*(n-r-1) := by omega
end S708
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S709
def spend (g c : Nat) := if g < c then c else 0
theorem charge (g c : Nat) (_p : g ≤ c) :
    spend g c ≤ (g+1)*(c-g) := by
  unfold spend
  split
  · have b := Nat.mul_le_mul_left g (show 1 ≤ c-g by omega)
    rw [Nat.mul_one] at b
    rw [Nat.add_mul,Nat.one_mul]; omega
  · omega
theorem sums (g : Nat) (l : List Nat) (h : ∀ c ∈ l, g ≤ c) :
    (l.map (spend g)).sum ≤ (g+1)*(l.map (fun c => c-g)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have q := charge g a (h a (by simp))
    have k := ih (fun c v => h c (by simp [v]))
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    omega
end S709
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S710
theorem floorCost : ∀ i : Fin 28, 0 < i.val →
    813 ≤ 29*(30-i.val)+(1+i.val^2)*i.val := by decide +kernel
theorem exclude (w B : Nat) (pos : 0 < B) (size : w ≤ 29)
    (a : w ≤ 27 → 870 ≤ B)
    (b : w=28 → ∃ d, 0 < d ∧ d ≤ 27 ∧
      29*(30-d)+(1+d^2)*d ≤ 31*(B-840))
    (c : w=29 → 856 ≤ B) : 855 ≤ B := by
  by_cases x : w=28
  · obtain ⟨d,i,j,q⟩ := b x
    have f : 813 ≤ 29*(30-d)+(1+d^2)*d := floorCost ⟨d,by omega⟩ i
    omega
  · omega
theorem lower (B : Nat) (q : B%2=0) (p : 0 < B)
    (h : B ≤ 840 → ∃ w, w ≤ 29 ∧ 855 ≤ B) : 842 ≤ B := by omega
end S710
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S711
theorem indicator (m : Nat) : m ≤ m%2+m*(m-1) := by
  by_cases a : m ≤ 1
  · omega
  have b := Nat.mul_le_mul_left m (show 1 ≤ m-1 by omega)
  rw [Nat.mul_one] at b
  omega
theorem outside (r t i a p q h : Nat) (x : p+i=r*t)
    (y : q+i+a+t=t*t) (z : p ≤ h+q) :
    r*t+t+a ≤ h+t*t := by omega
theorem rangeBound : ∀ t : Fin 57, 2 ≤ t.val →
    112 ≤ t.val*(58-t.val) := by decide +kernel
end S711
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S712
def parity : List Bool → Bool
 | [] => false
 | x::xs => x ^^ parity xs
theorem pair (x : Bool) (xs : List Bool) :
    parity (x::x::xs)=parity xs := by cases x <;> simp [parity]
theorem read (a b c d e : Bool)
    (h : (a ^^ b ^^ c) = (d ^^ e)) (p : a=false)
    (q : c=false) (s : d=false) : b=e := by
  subst a; subst c; subst d; simpa using h
end S712
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S713
theorem exterior (k d t c : Nat) (a : k ≤ 28)
    (p : 2 ≤ t) (q : t%2=0) (r : t+k ≤ c+d)
    (s : t*(58-t) ≤ c) : 58+k ≤ c+d := by
  by_cases b : t ≤ 56
  · have w : 112 ≤ t*(58-t) := by
      have m := Nat.mul_le_mul_right (t-2) b
      have l : (58-t)*t+t*t=58*t := by rw [← Nat.add_mul]; congr 1; omega
      have e : t*(t-2)+t*2=t*t := by rw [← Nat.mul_add]; congr 1; omega
      have f : 56*(t-2)+56*2=56*t := by rw [← Nat.mul_add]; congr 1; omega
      rw [Nat.mul_comm (58-t)] at l
      omega
    omega
  · omega
end S713
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S714
theorem budget (B k l q d K c a u : Nat) (tot : 2*B+56*k=K+c)
    (h : 114*k+a*(58-2*k)+u*(k-d) ≤ c)
    (p : 58-l ≤ a) (r : 58-l-q ≤ u) :
    58*k+(58-l)*(58-2*k)+K+(58-l-q)*(k-d) ≤ 2*B := by
  have x := Nat.mul_le_mul_right (58-2*k) p
  have y := Nat.mul_le_mul_right (k-d) r
  omega
end S714
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S715
theorem minimumCost (B k K q d : Nat) (r : k ≤ 28)
    (a : 2*q ≤ K) (b : d ≤ q)
    (p : 1740+K+(30-q)*(k-d) ≤ 2*B+2*k) :
    870 ≤ B ∧ (B=870 → q=k ∧ d=k ∧ K=2*q) := by
  by_cases h : q ≤ 27
  · have t := Nat.mul_le_mul_right (k-d) (show 3 ≤ 30-q by omega)
    omega
  by_cases u : q=28
  · rw [u] at p; omega
  · omega
end S715
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S716
theorem pairs : ∀ i j : Fin 14,
    let k := 2*(i.val+1)
    let l := 2*(j.val+1)
    k+l < 30 → 3480 < 3364+(58-2*k)*(58-2*l) := by decide +kernel
theorem contradiction (B q d K : Nat) (small : B ≤ 870)
    (a : 870 ≤ B) (b : B=870 → 0 < d ∧ K=2*q)
    (c : 0 < d → 2*q+26 ≤ K) : False := by omega
end S716
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S717
theorem middle : ∀ w : Fin 58, 31 ≤ w.val →
    1767 ≤ 30*w.val+w.val*(58-w.val) := by decide +kernel
theorem compress (w c e : Nat) (a : w ≤ 57)
    (b : c+e ≤ 870) (r : 30*w ≤ c+2*e)
    (d : w*(58-w) ≤ c) (f : c=w*(58-w) → e=0) :
    w ≤ 29 := by
  by_cases u : 31 ≤ w
  · have t : 1767 ≤ 30*w+w*(58-w) := middle ⟨w,by omega⟩ u
    omega
  by_cases v : w=30
  · subst w; omega
  · omega
end S717
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S718
theorem charge (g r a p : Nat) (h : 2 ≤ g) (par : r%2=0)
    (one : r=0 → p ≤ 2*a) (all : p ≤ g+r+a) :
    2*p ≤ (g+2)*(r+a) := by
  rw [Nat.add_mul]
  by_cases b : r=0
  · have l := Nat.mul_le_mul_right (r+a) h
    omega
  · have l := Nat.mul_le_mul_left g (show 2 ≤ r+a by omega)
    omega
theorem add (g p q x y : Nat) (a : 2*p ≤ (g+2)*x)
    (b : 2*q ≤ (g+2)*y) : 2*(p+q) ≤ (g+2)*(x+y) := by
  rw [Nat.mul_add (g+2)]
  omega
end S718
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S719
def need (g d : Nat) := (g-1)*(g-d)+(1+d^2)*d
theorem grid : ∀ w d : Fin 30, 0 < d.val → d.val < w.val →
    let g := 58-w.val
    870 < need g d.val ∨ (g+2)*(870-w.val*g) < 2*need g d.val := by
  decide +kernel
theorem vanish (w d R B : Nat) (size : w ≤ 29)
    (pos : 0 < d) (hi : d < w) (b : B ≤ 870)
    (cost : need (58-w) d ≤ R) (h : R ≤ B)
    (cap : 2*R ≤ (58-w+2)*(B-w*(58-w))) : False := by
  have x := grid ⟨w,by omega⟩ ⟨d,by omega⟩ pos hi
  dsimp only at x
  have a := Nat.mul_le_mul_left (58-w+2)
    (show B-w*(58-w) ≤ 870-w*(58-w) by omega)
  omega
end S719
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S720
theorem minimumCost (B k K q d : Nat) (r : k ≤ 28)
    (a : 2*q ≤ K) (b : d ≤ q)
    (p : 1740+K+(30-q)*(k-d) ≤ 2*B+2*k) :
    870 ≤ B ∧ (B=870 → q=k ∧ d=k ∧ K=2*q) := by
  by_cases h : q ≤ 27
  · have t := Nat.mul_le_mul_right (k-d) (show 3 ≤ 30-q by omega)
    omega
  by_cases u : q=28
  · rw [u] at p; omega
  · omega
def need (g d : Nat) := (g-1)*(g-d)+(1+d^2)*d
theorem grid : ∀ w d : Fin 30, 0 < d.val → d.val < w.val →
    let g := 58-w.val
    870 < need g d.val ∨ (g+2)*(870-w.val*g) < 2*need g d.val := by
  decide +kernel
theorem vanish (w d R B : Nat) (size : w ≤ 29)
    (pos : 0 < d) (hi : d < w) (b : B ≤ 870)
    (cost : need (58-w) d ≤ R) (h : R ≤ B)
    (cap : 2*R ≤ (58-w+2)*(B-w*(58-w))) : False := by
  have x := grid ⟨w,by omega⟩ ⟨d,by omega⟩ pos hi
  dsimp only at x
  have a := Nat.mul_le_mul_left (58-w+2)
    (show B-w*(58-w) ≤ 870-w*(58-w) by omega)
  omega
def EitherCase (B : Nat) : Prop :=
  (∃ k q d K : Nat, 0 < k ∧ k ≤ 28 ∧ d ≤ q ∧ 2*q ≤ K ∧
    (0 < d → 2*q+26 ≤ K) ∧ 1740+K+(30-q)*(k-d) ≤ 2*B+2*k) ∨
  (∃ w j R : Nat, w ≤ 29 ∧ 0 < j ∧ j < w ∧ need (58-w) j ≤ R ∧
    R ≤ B ∧ 2*R ≤ (58-w+2)*(B-w*(58-w)))
theorem oddFloor (B : Nat) (p : 0 < B) (e : B%2=0)
    (split : 0 < B → B ≤ 870 → EitherCase B) : 872 ≤ B := by
  by_cases h : B ≤ 870
  · rcases split p h with ⟨k,q,d,K,i,j,l,m,o,z⟩|⟨w,j,R,a,b,c,t,u,v⟩
    · obtain ⟨r,s⟩ := minimumCost B k K q d j m l z
      have a := s (by omega)
      omega
    · exact (vanish w j R B a b c h t u v).elim
  · omega
theorem rate (B P m : Nat) (b : 872 ≤ B) (c : B ≤ 30*P+m) :
    872 ≤ 30*P+m ∧ (m ≤ 1 → 30 ≤ P) := by omega
end S720
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S721
theorem rangeCost : ∀ i : Fin 29, 0 < i.val →
    112 ≤ 2*i.val*(58-2*i.val) := by decide +kernel
theorem cross (w k c : Nat) (x : 0 < k) (y : k ≤ w)
    (q : k%2=0) (z : w ≤ 57) (h : k*(58-k) ≤ c+w) :
    112-w ≤ c := by
  have a := rangeCost ⟨k/2,by omega⟩ (by dsimp; omega)
  dsimp only at a
  rw [show 2*(k/2)=k by omega] at a
  omega
end S721
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S722
theorem price : ∀ w : Fin 58, 30 ≤ w.val →
    2460 ≤ w.val*(112-w.val) := by decide +kernel
theorem covers (k l q r a : Nat) (x : 58 ≤ k+r)
    (y : 58 ≤ l+q) :
    (58 ≤ k+q ∨ 58 ≤ l+r) ∧ (a < k ∨ 58-a ≤ r) := by omega
end S722
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S723
theorem tangent (m j : Int) :
    2*j*m ≤ m*(m-1)+j*(j+1) := by
  have a : 0 ≤ (m-j)*(m-j-1) := by
    by_cases b : m ≤ j
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact Int.mul_nonneg (by omega) (by omega)
  rw [show m-j-1=m-(j+1) by omega,Int.sub_mul,Int.mul_sub,
    Int.mul_sub,Int.mul_add,Int.mul_one,Int.mul_comm m j] at a
  rw [Int.mul_sub,Int.mul_one,Int.mul_assoc]
  omega
theorem floor (u T B : Nat) (a : 6*T ≤ 3306+12*u)
    (b : 3364+2*u ≤ 2*B+T+116) (p : B%2=0) :
    1350 ≤ B := by omega
end S723
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S724
theorem clip (k r a : Nat) (h : k*r ≤ a+k*k) :
    k*(r-k) ≤ a := by
  rw [Nat.mul_sub]; omega
theorem monotone (xs : List Nat) (f h : Nat → Nat)
    (q : ∀ x ∈ xs, f x ≤ h x) :
    (xs.map f).sum ≤ (xs.map h).sum := by
  induction xs with
  | nil => simp
  | cons x t ih =>
    have a := q x (by simp)
    have b := ih (fun x h => q x (by simp [h]))
    simp only [List.map_cons,List.sum_cons]
    omega
end S724
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S725
theorem selected (k q : Nat) (b : q ≤ 57) (s : 58 ≤ k+q) :
    k*q+59*58 ≤ k*(58-k)+59*(k+q) := by
  by_cases h : k ≤ 58
  · have a := Nat.mul_le_mul_right (k+q-58) (show k ≤ 59 by omega)
    have z := Nat.mul_le_mul_left k s
    rw [Nat.mul_sub,Nat.mul_add] at a
    rw [Nat.mul_add] at z
    rw [Nat.mul_sub]; omega
  · have a := Nat.mul_le_mul_right (k-58) b
    have e := Nat.mul_le_mul_right q (show 58 ≤ k by omega)
    rw [Nat.mul_sub,Nat.mul_comm q] at a
    omega
theorem other (k q : Nat) (l : 2 ≤ k) (p : k%2=0) (b : q ≤ 57) :
    k*q+112 ≤ k*(58-k)+59*(k-2)+2*q := by
  have a := Nat.mul_le_mul_right (k-2) b
  have e := Nat.mul_le_mul_right q l
  rw [Nat.mul_sub, Nat.mul_comm q k] at a
  by_cases h : 58 ≤ k
  · omega
  have c : ∀ i : Fin 57, 2 ≤ i.val →
      112 ≤ i.val*(58-i.val) := by decide +kernel
  have w : 112 ≤ k*(58-k) := c ⟨k,by omega⟩ l
  omega
end S725
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S726
theorem long (u T M B : Nat) (lo : 760 ≤ u) (hi : u ≤ B)
    (a : 59*(3248+2*u)+112*(u-58) ≤ 118*B+57*T+2*M)
    (b : 2*T ≤ 1653+3*u) (c : 65*M ≤ 455*u+u*u) :
    1860 ≤ B := by
  by_cases x : B < 1860
  · have v := Nat.mul_le_mul_right (u-760) (show u+760 ≤ 2619 by omega)
    have w := Nat.mul_le_mul_left u lo
    rw [Nat.add_mul, Nat.mul_sub] at v
    omega
  · omega
end S726
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S727
theorem price (w h l K B u : Nat) (n : w+h+l=u) (s : w ≤ 58)
    (r : 58 ≤ w+h) (k : 4 ≤ K) (b : K*h+4*l ≤ 2*B) :
    K*(58-w)+4*(u-58) ≤ 2*B := by
  have a := Nat.mul_le_mul_left (K-4) (show 58-w ≤ h by omega)
  have q := Nat.mul_le_mul_right h k
  rw [Nat.sub_mul,Nat.sub_mul] at a
  omega
end S727
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S728
def a (u : Nat) :=
  if u < 319 then 4 else
  if u < 409 then 6 else
  if u < 491 then 8 else
  if u < 565 then 10 else
  if u < 631 then 12 else
  if u < 689 then 14 else
  if u < 739 then 16 else 18
def K (u : Nat) :=
  if u < 271 then 56 else
  if u < 365 then 54 else
  if u < 451 then 52 else
  if u < 529 then 50 else
  if u < 599 then 48 else
  if u < 661 then 46 else
  if u < 715 then 44 else 42
def w (u : Nat) :=
  if u < 309 then 5 else
  if u < 319 then 6 else
  if u < 343 then 6 else
  if u < 388 then 7 else
  if u < 414 then 8 else
  if u < 455 then 9 else
  if u < 491 then 10 else
  if u < 510 then 11 else
  if u < 546 then 12 else
  if u < 565 then 13 else
  if u < 585 then 14 else
  if u < 616 then 15 else
  if u < 631 then 16 else
  if u < 639 then 17 else
  if u < 665 then 18 else
  if u < 689 then 19 else
  if u < 693 then 21 else
  if u < 713 then 22 else
  if u < 732 then 23 else
  if u < 739 then 24 else
  if u < 742 then 27 else
  if u < 754 then 28 else 29
def v (x : Nat) := 1+x*(59-x)
def req (u : Nat) := K u*(58-w u)+4*(u-58)
def ok (u : Nat) := decide (a u+4 ≤ K u ∧ K u ≤ 58 ∧
    u < v (a u+2) ∧ u < v (K u-2) ∧ w u ≤ 58 ∧
    2*u+w u*(w u+1) < 2*(w u+1)*(58-a u) ∧ 3714 ≤ req u)
theorem scan : ∀ i : Fin 500, ok (260+i.val)=true := by decide +kernel
theorem middle (u B : Nat) (l : 260 ≤ u) (r : u < 760)
    (h : ok u=true → req u ≤ 2*B) (p : B%2=0) : 1858 ≤ B := by
  have c := scan ⟨u-260,by omega⟩
  dsimp only at c
  rw [show 260+(u-260)=u by omega] at c
  have x := h c
  have y := of_decide_eq_true c
  omega
end S728
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S729
theorem tree (q lost h : Nat) (p : 54 ≤ q) (r : lost ≤ 3)
    (b : 2*q ≤ h+2*lost+1) : 101 ≤ h := by omega
theorem short (u h B : Nat) (lo : 102 ≤ u)
    (a : u < 115 → 58*u ≤ 2*B)
    (b : 115 ≤ u → 101 ≤ h ∧ 54*h+2*u ≤ 2*B) :
    2842 ≤ B := by omega
end S729
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S730
theorem assembly (u B : Nat)
    (a : u < 260 → 2842 ≤ B)
    (b : 260 ≤ u → u < 760 → 3714 ≤ 2*B)
    (c : 760 ≤ u → 1860 ≤ B) (p : B%2=0) : 1858 ≤ B := by omega
theorem count (P m B : Nat) (x : 1858 ≤ B) (y : B ≤ 30*P+m)
    (z : 116 ≤ P+m) :
    (P=0 → 1858 ≤ m) ∧ (m ≤ 4 → 112 ≤ P) ∧
    (m ≤ 57 → 61 ≤ P) := by omega
end S730
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S731
theorem localCost (l n t I E : Nat)
    (f : I=if l=0 then 0 else 1)
    (h : l+2*n+E ≤ 2*t)
    (a : 0 < E → l+2*n+E+1 ≤ 2*t) :
    n+I ≤ t ∧ 2*(l-2)+E ≤ 4*(t-n-I) := by
  split at f <;> omega
end S731
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S732
theorem point (l z g f r : Nat)
    (h : (if l=0 then 0 else 1)+z=g+1)
    (c : r ≤ 2*l+3*z+f) :
    r-4 ≤ 2*(l-2)+3*g+f := by split at h <;> omega
theorem total (b s u g tail excess E : Nat)
    (a : b=s+u+g) (c : tail ≤ 2*excess+3*g+E)
    (p : 2*excess+E ≤ 4*u) : tail+g ≤ 4*(b-s) := by omega
end S732
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S733
theorem flow (x : Int) : x+x=2*x ∧ x+(-x)=0 := by omega
theorem sharp (m : Nat) (h : 2 ≤ m) :
    4*m-4=4*(7*m-(1+6*m)) ∧ 1+6*m < 7*m := by omega
end S733
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S734
theorem cross (q a r p b s : Nat) (x : 57 ≤ q+b+s)
    (y : 57 ≤ p+a+r) : 57 ≤ q+a+r ∨ 57 ≤ p+b+s := by omega
theorem centre (q k : Nat) (p : k ≤ 56) (h : q < 57-k) :
    k < 57-q := by omega
end S734
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S735
theorem covar (i t c kc sc z : Int)
    (h : z = 3250*(56*i-t+sc)-57*57*sc)
    (e : 57*c-kc ≤ t) :
    z + 3250*56*(c-i) ≤ 3250*(kc-c)+sc := by omega
end S735
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S736
theorem addVar (v w z a b t : Int) (i : v ≤ a) (j : w ≤ b) (k : z ≤ t) :
    v+w+2*z ≤ a+b+2*t := by omega
theorem grows (c d : Nat) (h : c ≤ d) (m : d+d ≤ 3250) :
    c*(3250-c) ≤ d*(3250-d) := by
  have t := Nat.mul_le_mul_left (d-c) (show c ≤ 3250-d by omega)
  rw [Nat.mul_comm (d-c) c] at t
  have u : 3250-c=(3250-d)+(d-c) := by omega
  rw [u, Nat.mul_add]
  have v := Nat.mul_le_mul_right (3250-d) (show c+(d-c) ≤ d by omega)
  rw [Nat.add_mul] at v
  omega
end S736
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S737
theorem light (F r : Nat) (h : 57 ≤ F+r) : 53 ≤ F+(r-4) := by omega
theorem centre (F k : Nat) (h : 57 ≤ F+k) : 53 ≤ F+(k-4) := by omega
theorem aggregate (F x j k v u t : Nat) (a : x+j=600)
    (b : 53*x ≤ F+u+v) (h : u+(k-3)*j ≤ t) :
    53*x + (k-3)*600 ≤ F+v+t+(k-3)*x := by
  rw [← a, Nat.mul_add]
  omega
end S737
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S738
theorem step (y h N R : Nat) (a : N ≤ y*R+y*R) :
    (y+h)*(N*N) ≤ y*((N+R*h)*(N+R*h)) := by
  have e : h*(N*N) ≤ y*(N*(R*h))+y*((R*h)*N) := by
    calc
      _ = N*(N*h) := by ac_rfl
      _ ≤ (y*R+y*R)*(N*h) := Nat.mul_le_mul_right _ a
      _ = _ := by rw [Nat.add_mul]; ac_rfl
  simp only [Nat.add_mul, Nat.mul_add]
  omega
theorem propagate (n x y N R p : Nat) (a : N ≤ y*R+y*R)
    (b : y ≤ x) (t : 0 < y) (c : y*(n-y)*p < N*N) :
    x*(n-x)*p < (N+R*(x-y))*(N+R*(x-y)) := by
  have s := step y (x-y) N R a
  rw [Nat.add_sub_of_le b] at s
  apply Nat.lt_of_mul_lt_mul_left
  apply Nat.lt_of_lt_of_le _ s
  calc
    y*(x*(n-x)*p) = x*(y*(n-x)*p) := by ac_rfl
    _ ≤ x*(y*(n-y)*p) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
    _ < _ := Nat.mul_lt_mul_of_pos_left c (by omega)
end S738
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S739
def choose (s : Nat) := if s ≤ 1934 then 9 else if s ≤ 2044 then 7 else if s ≤ 2116 then 6 else 5
def budget (s k : Nat) := min s (min ((4446-s)/k) (4*(2223-s)/(k-3)))
def valid (s : Nat) : Bool :=
  let k := choose s
  let V := 64*s*(3250-s)
  let g := 3250*(57-k)-57*s
  let D := 3250*V/(V+g*g)
  let y := 600-budget s k
  let p := V+64*D*(3250-D)+2*(3250*(k-1)+s)*D
  let R := 3250*(56-k)-57*(s+D)
  let N := R*y+3250*600*(k-3)-3250*(4*(2223-s)+(k-4)*D)
  decide (4 ≤ k ∧ k ≤ 9 ∧ 0 < g ∧ 2*D ≤ 3250 ∧ 0 < y ∧
    0 < R ∧ 0 < N ∧ N ≤ y*R+y*R ∧ y*(3250-y)*p < N*N)
theorem scan : ∀ i : Fin 2224, valid i.val = true := by decide +kernel
end S739
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S740
theorem entry (p : Nat) (t : Int) (a : ((p:Int)+t)%2=0) :
    let h : Nat := if (p:Int)+t=0 then 0 else 1
    let z : Nat := if t=0 then 0 else 1
    let L := p/2+z-h
    p+2*z=2*h+p%2+2*L ∧
    (L=0 ↔ (z=0 ∧ (p=0 ∨ p=2)) ∨ (z=1 ∧ h=1 ∧ p≤1)) ∧
    (t = -1 → 1 ≤ L) := by
  dsimp
  split <;> split <;> omega
theorem balance (P d m b L : Nat) (f : 2224 ≤ b)
    (h : 30*P+2*d=2*b+m+2*L) :
    30*P+2*d=4448+m+2*(b-2224)+2*L ∧ (d=0 → 149 ≤ P) := by omega
end S740
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S741
def admissible (r : Nat) (L : List (Nat × Nat)) :=
  ∀ t ∈ L, r ≤ t.1+t.2
theorem price (r : Nat) (L : List (Nat × Nat)) (h : admissible r L) :
    r*L.length ≤ (L.map Prod.fst).sum+(L.map Prod.snd).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have b := h a (by simp)
    have c := ih (fun t ht => h t (by simp [ht]))
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
    omega
theorem weight (a b : Nat) (h : 2*a=4*b) : a=2*b := by omega
end S741
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S742
def gap (s : Nat) := 145*3250-115*(2*s+151)
def mass (s : Nat) := 3250*(4*s+151)-(2*s+151)^2
abbrev impossible (s : Nat) := 151*(gap s)^2 ≤ 225*3099*mass s
theorem checkAll : ∀ i : Fin 1077, 0 < gap i.val ∧
    (2*i.val+151)^2 ≤ 3250*(4*i.val+151) ∧ ¬ impossible i.val := by
  decide +kernel
theorem cutoff (s : Nat) (small : s ≤ 1076) (h : impossible s) : False :=
  (checkAll ⟨s,by omega⟩).2.2 h
end S742
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S743
theorem connected (a b : Nat) (x : 485 ≤ a) (y : 1012 ≤ b)
    (h : 13225*(a*b) ≤ 225*((3250-a)*(3250-b))) : False := by
  have c := Nat.mul_le_mul x y
  have d := Nat.mul_le_mul (show 3250-a ≤ 2765 by omega) (show 3250-b ≤ 2238 by omega)
  omega
theorem rows (s j x h R : Nat) (p : x ≤ 150) (q : h ≤ j)
    (l : 1227 ≤ R) (u : R ≤ s+x+h) :
    1077 ≤ s+j ∧ s+j-1077=(150-x)+(j-h)+(s+x+h-1227) ∧
    (s+j=1077 → x=150 ∧ h=j ∧ R=1227) := by omega
end S743
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S744
theorem price (c r t : Nat) (u : r ≤ 3*t+c) (a : 0 < r → c=0 → 4 ≤ t) :
    (if 0 < r then 12 else 0)+(if 22 ≤ r then 12 else 0)+
    (if 22 ≤ r ∧ 0 < c then 6 else 0) ≤
    3*t+(if 0 < c then 12 else 0)+(c-4) := by
  repeat' first | split | omega
theorem total (s j z P d a L : Nat) (h : 1077 ≤ s+j)
    (e : a ≤ d) (u : L ≤ 4*(d-a))
    (p : 12*(s+j)+6*z ≤ 30*P+12*a+L) :
    3*2154+3*z+4*(d-a) ≤ 3*(5*P+2*d) ∧ 2154 ≤ 5*P+2*d ∧
    (d=0 → 431 ≤ P) := by omega
end S744
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S745
def cap (q : Nat) := q*((q-1)/2)
def bonus (q : Nat) := if 56 ≤ q then 9024 else 0
theorem grid : ∀ i : Fin 58,
    10*min (cap i.val) 30+bonus i.val ≤ 3*(i.val*(i.val-1))+84 := by decide +kernel
theorem envelope (q e t z : Nat) (r : q ≤ 57)
    (a : e ≤ cap q) (b : e ≤ 3*t+z) :
    10*e+bonus q ≤ 3*(q*(q-1))+84+30*(t-10)+10*z := by
  have h := grid ⟨q,by omega⟩
  dsimp only at h
  omega
end S745
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S746
theorem combine (I h u g J T A P m B : Nat)
    (a : I+h+58*u ≤ u*u) (b : A+J+T ≤ 10*(P+m))
    (c : h ≤ 3*T+m) (d : 10*B+9024*g ≤ 10*h+3*I+84*u+30*J+10*m) :
    10*B+9024*g+90*u+30*A+9*T ≤ 3*(u*u)+300*(P+m)+17*m := by omega
end S746
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S747
theorem endgame (u l g m : Nat) (lo : 102 ≤ u) (cost : 10*u ≤ 1250+6*l)
    (cap : 680*u+9024*g ≤ 3*(u*u)+37500+17*m+460*l)
    (q : 29*u+29*m ≤ 3750+28*l)
    (a : 0 < l → 2 ≤ g ∧ l+114 ≤ u) : False := by
  by_cases t : 0 < l
  · obtain ⟨_,_⟩ := a t
    have h := Nat.mul_le_mul_left u (show u ≤ 141 by omega)
    omega
  · have h := Nat.mul_le_mul_right (u-102) (show u ≤ 125 by omega)
    rw [Nat.mul_sub, Nat.mul_sub] at h
    omega
end S747
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S748
def Cases (u P m : Nat) : Prop :=
  (165 ≤ u ∧ 4*u+6*105 ≤ 10*(P+m)) ∨
  (221 ≤ u ∧ 4*u+5*95 ≤ 10*(P+m)) ∨
  (265 ≤ u ∧ 4*u+5*45 ≤ 10*(P+m)) ∨
  (288 ≤ u ∧ 4*u+5*24 ≤ 10*(P+m)) ∨
  (∃ l h T : Nat, 275 ≤ u ∧ u=l+h+5 ∧ 25 ≤ h ∧
    4*l+9*h+T ≤ 10*P+9*m ∧ 2*l ≤ 6*T+2*m)
theorem endgame (u P m : Nat) (c : Cases u P m) : 126 ≤ P+m := by
  rcases c with a|a|a|a|⟨l,h,T,a,b,c,d,e⟩ <;> omega
end S748
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S749
theorem endgame (u w P m : Nat) (lo : 319 ≤ u)
    (a : u ≤ 10*P+m) (b : 12*u ≤ 30*P+12*m+12*w)
    (c : u ≤ 320 → w ≤ 6) (d : u ≤ 408 → w ≤ 8)
    (e : 409 ≤ u → (1600-u)*w ≤ 56*u) :
    126 ≤ P+m := by
  by_cases h : u ≤ 408
  · omega
  by_cases f : P+m ≤ 125
  · have t := e (by omega)
    have r := Nat.mul_le_mul_right w (show 350 ≤ 1600-u by omega)
    have v := Nat.mul_le_mul_right w (show 1088 ≤ 1600-u by omega)
    omega
  · omega
end S749
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S750
def Bounds (P d m b B L : Nat) : Prop :=
  m ≤ d ∧ b+L=30*P+d ∧ B ≤ b ∧ B ≤ 30*P+m ∧
  (B=0 → 2224 ≤ b ∧ 4448+m ≤ 30*P+2*d ∧ 2154 ≤ 5*P+2*d) ∧
  (0 < B → 872 ≤ B ∧ (m ≤ 4 → 1858 ≤ B ∧ 126 ≤ P+m))
theorem results (P d m b B L : Nat) (h : Bounds P d m b B L) :
    872+L ≤ 30*P+d ∧
    (30*P+d=872 → m=d ∧ P ≤ 28 ∧ 32 ≤ m ∧ B=872 ∧ L=0) ∧
    (d=0 → 126 ≤ P ∧ (B=0 → 431 ≤ P)) ∧
    (P=0 → 872 ≤ m ∨ 2224 ≤ d) ∧
    (m ≤ 871 → d ≤ 2223 → 0 < P) := by
  unfold Bounds at h
  omega
theorem noCopy (p e : Nat) (t : Int) (a : (p:Int)+t+e=1540) (b : p=0) :
    (e=1540 ↔ t=0) ∧ (e:Int)%2=t%2 := by omega
end S750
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

def EvenData (P d b : Nat) : Prop :=
  ∃ s j z a L : Nat, s ≤ b ∧
    (b ≤ 2223 → ∃ x : Nat,
      let k := S739.choose s
      let V := 64*s*(3250-s)
      let g := 3250*(57-k)-57*s
      let D := 3250*V/(V+g*g)
      let y := 600-S739.budget s k
      let p := V+64*D*(3250-D)+2*(3250*(k-1)+s)*D
      let R := 3250*(56-k)-57*(s+D)
      let N := R*y+3250*600*(k-3)-3250*(4*(2223-s)+(k-4)*D)
      4 ≤ k → k ≤ 9 → 0 < g → 2*D ≤ 3250 → 0 < y → 0 < R → 0 < N →
      y ≤ x ∧ (N+R*(x-y))*(N+R*(x-y)) ≤ x*(3250-x)*p) ∧
    (s ≤ 1076 → ∃ x h r : Nat, (151 ≤ x → S742.impossible s) ∧
      (x ≤ 150 → h ≤ j ∧ 1227 ≤ r ∧ r ≤ s+x+h)) ∧
    a ≤ d ∧ L ≤ 4*(d-a) ∧ 12*(s+j)+6*z ≤ 30*P+12*a+L

theorem even (P d b : Nat) (v : EvenData P d b) :
    2224 ≤ b ∧ 2154 ≤ 5*P+2*d := by
  obtain ⟨s,j,z,a,L,i,tests,peel,c,t,q⟩ := v
  constructor
  · apply Nat.le_of_not_gt
    intro small
    obtain ⟨x,f⟩ := tests (by omega)
    have r : S739.valid s=true := S739.scan ⟨s,by omega⟩
    unfold S739.valid at r
    obtain ⟨r1,r2,r3,r4,r5,r6,r7,r8,r9⟩ := of_decide_eq_true r
    obtain ⟨lo,hi⟩ := f r1 r2 r3 r4 r5 r6 r7
    exact Nat.not_lt_of_le hi (S738.propagate 3250 x _ _ _ _ r8 lo r5 r9)
  · have lower : 1077 ≤ s+j := by
      by_cases m : s ≤ 1076
      · obtain ⟨x,h,r,e,u⟩ := peel m
        have k : x ≤ 150 := by
          by_cases y : 151 ≤ x
          · exact (S742.cutoff s m (e y)).elim
          · omega
        obtain ⟨f,g,n⟩ := u k
        exact (S743.rows s j x h r k f g n).1
      · omega
    exact (S744.total s j z P d a L lower c t q).2.1

def ZeroData (u B P m : Nat) : Prop :=
  102 ≤ u ∧ u ≤ B ∧
  (u < 260 → ∃ h, (u < 115 → 58*u ≤ 2*B) ∧
    (115 ≤ u → 101 ≤ h ∧ 54*h+2*u ≤ 2*B)) ∧
  (260 ≤ u → u < 760 → S728.ok u=true → S728.req u ≤ 2*B) ∧
  (760 ≤ u → ∃ T M : Nat, 59*(3248+2*u)+112*(u-58) ≤ 118*B+57*T+2*M ∧
    2*T ≤ 1653+3*u ∧ 65*M ≤ 455*u+u*u) ∧
  (u < 165 → ∃ l g A I h J T : Nat,
    10*u ≤ A+6*l ∧ 58*u ≤ 2*B+56*l ∧ (0 < l → 2 ≤ g ∧ l+114 ≤ u) ∧
    I+h+58*u ≤ u*u ∧ A+J+T ≤ 10*(P+m) ∧ h ≤ 3*T+m ∧
    10*B+9024*g ≤ 10*h+3*I+84*u+30*J+10*m) ∧
  (165 ≤ u → u ≤ 318 → S748.Cases u P m) ∧
  (319 ≤ u → ∃ w : Nat, u ≤ 10*P+m ∧ 12*u ≤ 30*P+12*m+12*w ∧
    (u ≤ 320 → w ≤ 6) ∧ (u ≤ 408 → w ≤ 8) ∧
    (409 ≤ u → (1600-u)*w ≤ 56*u))

theorem quiet (u B P m : Nat) (v : ZeroData u B P m)
    (par : B%2=0) (ledger : B ≤ 30*P+m) : 1858 ≤ B ∧ 126 ≤ P+m := by
  obtain ⟨lo,hi,a,b,c,d,e,f⟩ := v
  constructor
  · by_cases l : u < 260
    · obtain ⟨h,q,r⟩ := a l
      exact Nat.le_trans (by decide) (S729.short u h B lo q r)
    by_cases w : u < 760
    · exact S728.middle u B (by omega) w (b (by omega) w) par
    obtain ⟨T,M,i,j,k⟩ := c (by omega)
    exact Nat.le_trans (by decide) (S726.long u T M B (by omega) hi i j k)
  · by_cases l : u < 165
    · obtain ⟨n,g,A,I,h,J,T,x,y,z,p,q,r,t⟩ := d l
      have k := S746.combine I h u g J T A P m B p q r t
      apply Nat.le_of_not_gt
      intro left
      exact S747.endgame u n g m lo (by omega) (by omega) (by omega) z
    by_cases mid : u ≤ 318
    · exact S748.endgame u P m (e (by omega) mid)
    obtain ⟨w,i,j,k,r,t⟩ := f (by omega)
    exact S749.endgame u w P m (by omega) i j k r t

structure Inputs (s : List Table) (P : Nat) where
  copies : tot s Table.p=30*P
  parity : tot s oddE%2=0
  positive : 0 < tot s oddE → tot s oddE ≤ 870 → S720.EitherCase (tot s oddE)
  vanish : 0 < tot s oddE → tot s oddFix ≤ 4 →
    ∃ u, ZeroData u (tot s oddE) P (tot s oddFix)
  spectral : tot s oddE=0 → EvenData P (tot s paid) (tot s bad)

theorem joined (s : List Table) (P : Nat) (v : Inputs s P) :
    S750.Bounds P (tot s paid) (tot s oddFix) (tot s bad) (tot s oddE) (tot s loss) := by
  obtain ⟨cp,pr,od,zero,ev⟩ := v
  obtain ⟨a,b,c,d⟩ := aggregate s
  rw [cp] at a c d
  refine ⟨nested s,a,b,c,?_,?_⟩
  · intro h
    obtain ⟨e,f⟩ := even _ _ _ (ev h)
    exact ⟨e,by omega,f⟩
  · intro h
    refine ⟨S720.oddFloor _ h pr od,?_⟩
    intro m
    obtain ⟨u,j⟩ := zero h m
    exact quiet _ _ _ _ j pr c

theorem finalBound (s : List Table) (P : Nat) (v : Inputs s P) :
    872+tot s loss ≤ 30*P+tot s paid ∧
    (tot s paid=0 → 126 ≤ P ∧ (tot s oddE=0 → 431 ≤ P)) ∧
    (tot s oddFix ≤ 871 → tot s paid ≤ 2223 → 0 < P) := by
  obtain ⟨a,_,b,_,c⟩ := S750.results _ _ _ _ _ _ (joined s P v)
  exact ⟨a,b,c⟩
#print axioms aggregate
#print axioms even
#print axioms quiet
#print axioms joined
#print axioms finalBound
end Bridge
