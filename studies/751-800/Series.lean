import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S751
theorem project (h a b f j : Bool) (z : j=false) :
    ((h ^^ a ^^ b)=f) ↔ ((a ^^ j)=(h ^^ b ^^ f)) := by
  subst j
  cases h <;> cases a <;> cases b <;> cases f <;> decide
theorem inverse (h t : Bool) : (h ^^ t ^^ t)=h := by
  cases h <;> cases t <;> decide
end S751
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S752
theorem collision {α : Type} (N : α → α → Prop) (z y u v : α)
    (one : ∀ a b, N z a → N a y → N z b → N b y → a=b)
    (a : N z u) (b : N u y) (c : N z v) (e : N v y) : u=v :=
  one u v a b c e
theorem weight (k d t a v : Nat) (h : v+2*a=k+t)
    (i : a ≤ k) (j : a+d ≤ t) :
    d ≤ v ∧ k ≤ v+t ∧ t ≤ v+k ∧ (v=0 → d=0 ∧ k=t) := by omega
end S752
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S753
theorem read (h d : Bool) : (h ^^ d)=false ↔ h=d := by
  cases h <;> cases d <;> decide
theorem rows {α : Type} (h d : α → Bool) :
    (∀ i, (h i ^^ d i)=false) ↔ h=d := by
  constructor
  · intro a
    exact funext fun i => (read _ _).mp (a i)
  · intro a i
    exact (read _ _).mpr (congrFun a i)
end S753
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S754
theorem interval : ∀ i : Fin 57, 2 ≤ i.val → 112 ≤ i.val*(58-i.val) := by decide +kernel
theorem price (v c t k r : Nat) (p : 2 ≤ v) (even : v%2=0) (a : t+r ≤ c) (b : v ≤ k+t)
    (j : v ≤ 56 → v*(58-v) ≤ c) : min 112 (58+r) ≤ c+k := by
  by_cases h : v ≤ 56
  · have x : 112 ≤ v*(58-v) := interval ⟨v,by omega⟩ p
    have y := j h
    omega
  · omega
end S754
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S755
theorem coord (n b : Nat) (p : n%2=0) (q : b ≤ 1) (r : b ≤ n) :
    ∃ u : Nat, n=2*b+2*u := by
  exact ⟨n/2-b,by omega⟩
theorem exactSlack (c a k d u w : Nat) (p : c=2*k+2*u) (q : a=d+w) :
    2*k+d ≤ c+a ∧ (c+a=2*k+d ↔ u=0 ∧ w=0) := by omega
end S755
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S756
def charge (a b : Nat) (p : Bool × Nat) : Prop :=
  (if p.1 then a else b) ≤ p.2
theorem collect (a b : Nat) (L : List (Bool × Nat))
    (h : ∀ p ∈ L, charge a b p) :
    (L.filter Prod.fst).length*a+(L.filter (fun p => !p.1)).length*b ≤
    (L.map Prod.snd).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have c := h p (by simp)
    have e := ih (fun t r => h t (by simp [r]))
    unfold charge at c
    cases t : p.1 <;> simp [List.filter_cons,t,Nat.add_mul] at c ⊢ <;> omega
theorem eliminate (R k S A B : Nat) (h : S=R+56*k)
    (a : A+B ≤ S) : A+B ≤ R+56*k := by omega
end S756
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S757
theorem large (R k z : Nat) (r : R ≤ 2412) (a : z ≤ 57)
    (p : k%2=0) (q : 112*z+112*(57-z) ≤ R+56*k) : 72 ≤ k := by omega
theorem normal (R k d z : Nat) (p : d ≤ k) (a : z ≤ 57)
    (q : z*(2*k+d)+(57-z)*(58+k-d) ≤ R+56*k) :
    3306+k+z*(k+2*d) ≤ R+57*d+58*z := by
  have h : z*(58+k-d) ≤ 57*(58+k-d) := Nat.mul_le_mul_right _ a
  have h' : z*d ≤ z*(58+k) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.sub_mul] at q
  simp only [Nat.mul_sub,Nat.mul_add,Nat.mul_left_comm z 2] at q h h' ⊢
  omega
end S757
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S758
theorem witnesses (z l u r : Nat) (p : l=1+z+2*u+r) :
    z < l ∧ (l=z+1 ↔ u=0 ∧ r=0) := by omega
theorem separate {α : Type} (f : α → α) (u v b : α)
    (x : f b=u) (y : f b=v) : u=v := x.symm.trans y
end S758
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S759
def fee (z : Nat) := z+1-z%2
theorem rounded (z n : Nat) (h : z ≤ n) (p : n%2=1) :
    fee z ≤ n ∧ 1 ≤ fee z ∧ z ≤ fee z := by unfold fee; omega
theorem add (L : List (Nat × Nat))
    (h : ∀ p ∈ L, p.1 ≤ p.2 ∧ p.2%2=1) :
    (L.map (fun p => fee p.1)).sum ≤ (L.map Prod.snd).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have x := h p (by simp)
    exact Nat.add_le_add (rounded _ _ x.1 x.2).1
      (ih (fun q r => h q (by simp [r])))
end S759
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S760
def test (i j : Nat) : Bool :=
  let d := 2*i
  decide (894+3*d*j ≤ 56*d+58*j →
    (d ≤ 10 → 12 ≤ j) ∧ (d=12 → 11 ≤ j) ∧ (d=14 → 7 ≤ j))
theorem grid : ∀ i : Fin 29, ∀ j : Fin 58, test i.val j.val=true := by decide +kernel
theorem oddCharge (n z : Nat) (a : 12 ≤ z) (b : z ≤ n) (c : n%2=1) :
    13 ≤ n := by omega
end S760
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S761
def val (k d : Nat) := 3364+k*(k+2*d)
theorem grid : ∀ i : Fin 6, ∀ j : Fin 33,
    2414+59*(2*i.val)+58*(2*j.val) ≤ val (2*j.val) (2*i.val) := by decide +kernel
theorem push (k d z R : Nat) (p : z < k) (a : k+2*d ≤ 58)
    (b : 3306+k+z*(k+2*d) ≤ R+57*d+58*z) :
    val k d ≤ R+59*d+58*k := by
  have e := Nat.mul_le_mul_left (k-(z+1)) a
  rw [Nat.sub_mul,Nat.sub_mul, Nat.add_mul, Nat.add_mul] at e
  have g := Nat.mul_le_mul_right (k+2*d) (show z+1 ≤ k by omega)
  rw [Nat.add_mul] at g
  unfold val
  omega
end S761
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S762
theorem grid : ∀ i : Fin 5, ∀ j : Fin 58,
    let d := 2+2*i.val
    let z := j.val
    2490+56*d+58*z ≤ 3305+z*(3*d+z) := by decide +kernel
theorem push (k d z R : Nat) (h : d+z ≤ k+1)
    (p : 3306+k+z*(k+2*d) ≤ R+57*d+58*z) :
    3305+z*(3*d+z) ≤ R+56*d+58*z := by
  have t := Nat.mul_le_mul_left z h
  simp only [Nat.mul_add, Nat.mul_left_comm z 2, Nat.mul_left_comm z 3] at p t ⊢
  omega
end S762
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S763
theorem sumBound (L : List (Nat × Nat)) (R a b : Nat)
    (p : (L.map Prod.fst).sum ≤ a)
    (q : (L.map Prod.snd).sum ≤ b) (h : a+b ≤ R) :
    (L.map (fun x => x.1+x.2)).sum ≤ R := by
  have eq : (L.map (fun x => x.1+x.2)).sum =
      (L.map Prod.fst).sum+(L.map Prod.snd).sum := by
    clear p q
    induction L with
    | nil => rfl
    | cons t ts ih => simp only [List.map_cons,List.sum_cons]; omega
  omega
end S763
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S764
theorem charge (k d g A B : Nat) (p : g ≤ d) (i : g ≤ A)
    (e : 13*(d-g) ≤ B) (h : A+B ≤ k) :
    d+12*(d-g) ≤ k ∧ (k ≤ d+54 → d ≤ g+4) ∧
    (k ≤ d+54 → 12 ≤ d → 8 ≤ g) := by omega
end S764
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S765
theorem tangent (g a : Nat) : 2*a*g ≤ g*(g-1)+a*(a+1) := by
  have t : g ≤ g*g := by
    by_cases b : 0 < g
    · simpa using Nat.mul_le_mul_left g (show 1 ≤ g by omega)
    · simp [show g=0 by omega]
  by_cases h : g ≤ a
  · have b := Nat.mul_le_mul_left (a-g) (show g ≤ a+1 by omega)
    have e := Nat.mul_le_mul_right g h
    have f := Nat.mul_le_mul_right (a+1) h
    rw [Nat.sub_mul, Nat.sub_mul] at b
    simp only [Nat.sub_mul,Nat.mul_add,Nat.mul_sub,Nat.mul_one,Nat.mul_comm g a,Nat.mul_assoc] at b e f ⊢
    omega
  · have b := Nat.mul_le_mul_left (g-a) (show a+1 ≤ g by omega)
    have e := Nat.mul_le_mul_right g (show a ≤ g by omega)
    have f := Nat.mul_le_mul_right (a+1) (show a ≤ g by omega)
    rw [Nat.sub_mul, Nat.sub_mul] at b
    simp only [Nat.sub_mul,Nat.mul_add,Nat.mul_sub,Nat.mul_one,Nat.mul_comm g a,Nat.mul_assoc] at b e f ⊢
    omega
end S765
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S766
theorem localBound (d g k Q : Nat) (a : 12 ≤ d) (b : g ≤ d)
    (c : d+12*(d-g) ≤ k) (t : 22*g ≤ Q+132) :
    792 ≤ 11*k+5*Q := by omega
theorem total (x y K L Q M : Nat) (a : 72*x ≤ K)
    (b : 792*y ≤ 11*L+5*Q) (c : Q ≤ M) :
    792*(x+y) ≤ 11*(K+L)+5*M := by omega
end S766
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S767
theorem mixed (d g k U Q : Nat) (h : g ≤ d)
    (a : d+12*(d-g) ≤ k) (p : 30*g ≤ Q+240)
    (q : 16 ≤ d ∨ (d=12 ∧ 132 ≤ U) ∨ (d=14 ∧ 98 ≤ U)) :
    432 ≤ 6*(2*k+U)+Q := by omega
theorem combine (x y i j L R Q : Nat) (a : 72*x ≤ i)
    (b : 432*y ≤ 6*(2*j+L)+Q) (c : i+j ≤ R) (d : j+L ≤ R) :
    432*(x+y) ≤ 12*R+Q := by omega
end S767
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S768
def allowed (w : Nat) : Bool :=
  let M := w*(w-1)
  decide (1584*w ≤ 26532+21*M ∧ 792*w ≤ 26532+5*M ∧ 432*w ≤ 28944+M)
theorem scan : ∀ i : Fin 202, allowed i.val=true → i.val ≤ 24 := by decide +kernel
theorem bound (w K R : Nat) (r : R ≤ 2412) (a : 12*w ≤ K)
    (b : K ≤ R) (c : 2*K ≤ R+w*(w-1))
    (e : 792*w ≤ 11*K+5*(w*(w-1))) (f : 432*w ≤ 12*R+w*(w-1)) : w ≤ 24 := by
  apply scan ⟨w,by omega⟩
  unfold allowed
  exact decide_eq_true (by dsimp; omega)
end S768
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S769
theorem trim (w K E p : Nat) (a : w ≤ 24)
    (b : 2*K+E ≤ 2412+w*(w-1))
    (c : 792*w+5*E ≤ 11*K+5*(w*(w-1)))
    (d : 72*w+60*p ≤ K+10*E) (h : 72*w ≤ K+60*p) : w ≤ 22 := by
  by_cases t : w ≤ 22
  · exact t
  rcases show w=23 ∨ w=24 by omega with r|r <;> subst w <;> omega
end S769
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S770
structure Record (B : Nat) where
  w : Nat
  K : Nat
  rigidity : 30 ≤ w
  small : 12*w ≤ K
  degree : K ≤ 2*B
  pairs : 2*K ≤ 2*B+w*(w-1)
  primary : 792*w ≤ 11*K+5*(w*(w-1))
  mixed : 432*w ≤ 24*B+w*(w-1)
theorem grid : ∀ i : Fin 202, 30 ≤ i.val →
    let w := i.val
    let M := w*(w-1)
    26532+21*M < 1584*w ∨ 26532+5*M < 792*w ∨ 28944+M < 432*w := by decide +kernel
theorem floor (B : Nat) (p : 0 < B) (e : B%2=0)
    (data : 0 < B → B ≤ 1206 → Record B) : 1208 ≤ B := by
  by_cases q : B ≤ 1206
  · obtain ⟨w,K,r,s,d,t,a,b⟩ := data p q
    have h := grid ⟨w,by omega⟩ r
    dsimp only at h
    omega
  · omega
end S770
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S771
theorem cancel (g ag : Bool) (h : g=ag) : (g ^^ ag)=false ∧
    ((!g) ^^ (!ag))=false := by subst ag; cases g <;> decide
theorem matrix (d l g a : Bool) (h : d=(l ^^ g ^^ a)) (p : g=a) :
    d=l := by subst a; subst d; cases g <;> cases l <;> decide
end S771
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S772
theorem internalMoment (q : Nat) (p : q%2=1) :
    3*(q-1) ≤ q*(q-1) := by
  by_cases h : 3 ≤ q
  · exact Nat.mul_le_mul_right _ h
  · rw [show q=1 by omega]; decide
theorem scan : ∀ i : Fin 1568, let s := i.val+58
    (3*3248+s*(s-58) ≤ 168*s ∨ 3250*3248 ≤ 50*s*(3250-s)) ∧
    (s=58 ∨ 3*3248+s*(s-58) < 168*s ∨ 3250*3248 < 50*s*(3250-s)) := by
  decide +kernel
end S772
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S773
theorem layers (Y Z a b c d : Nat) (x : 2*Y=58*56)
    (n : 58+Y+Z=3250) (p : 2+2*a=56) (q : a+b+2=57)
    (r : 2*c=58) (s : c+d=57) :
    Y=1624 ∧ Z=1568 ∧ a=27 ∧ b=28 ∧ c=29 ∧ d=28 := by omega
end S773
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S774
theorem parity (L : List Nat) :
    L.sum=(L.map (fun n => n%2)).sum+2*(L.map (fun n => n/2)).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons]; omega
theorem layers (s i j k t : Nat) (p : i ≤ 2*s) (q : j ≤ 2*s)
    (e : k+t ≤ 3248+i+j) : k+t ≤ 3248+4*s := by omega
end S774
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S775
theorem pressure (t f B s : Nat) (p : B=1624+s)
    (a : 3248 ≤ t+2*f+2*s) (h : f ≤ 4*(B-f)) (l : f ≤ B) :
    3248 ≤ 5*t+18*s := by omega
end S775
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S776
theorem charge (v c w : Nat) (e : v%2=0) (p : 0 < v) (l : 58 ≤ c)
    (a : v ≤ 56 → 112 ≤ c) (h : v+c ≤ 58+w) : 56 ≤ w := by omega
theorem total (n a b s : Nat) (h : 56*n ≤ 28*a+29*b)
    (t : a+b ≤ 4*s) : 56*n ≤ 116*s := by omega
end S776
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S777
theorem count (a n s t E H L : Nat)
    (e : E ≤ 2*s) (h : H ≤ 2*E) (l : L ≤ 2*s)
    (p : t ≤ 2*a+E+H+L) (u : 27*a ≤ 29*n) :
    t ≤ 2*a+8*s ∧ 27*t ≤ 58*n+216*s := by omega
theorem exception (q h : Nat) (p : 28 ≤ q+h) (a : h ≤ 1) :
    27 ≤ q := by omega
end S777
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S778
theorem cut (B s a t n : Nat) (e : B=1624+s) (h : B%2=0)
    (p : 3248 ≤ 5*t+18*s) (q : t ≤ 2*a+8*s)
    (r : 27*a ≤ 29*n) (u : 56*n ≤ 116*s) : 1666 ≤ B := by omega
theorem limit : 3248 ≤ 5*500+18*42 ∧ 500 ≤ 2*93+8*42 ∧
    27*93 ≤ 29*87 ∧ 56*87 ≤ 116*42 := by decide
end S778
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S779
theorem grid : ∀ i : Fin 1566, let s := i.val+60
    3*3320+s*(s-58) ≤ 168*s ∨ 3250*3320 ≤ 50*s*(3250-s) := by decide +kernel
theorem large (s cut : Nat) (a : 60 ≤ s) (b : s ≤ 1625)
    (p : 168*s ≤ 3*cut+s*(s-58)) (q : 50*s*(3250-s) ≤ 3250*cut) :
    3320 ≤ cut := by
  have h := grid ⟨s-60,by omega⟩
  dsimp only at h
  rw [show s-60+60=s by omega] at h
  omega
theorem join (s B m c : Nat) (lo : 58 ≤ s) (p : s%2=0)
    (u : 3248 ≤ c) (a : c ≤ 2*B) (b : c ≤ 2*m)
    (x : s=58 → 1666 ≤ B) (y : 60 ≤ s → 3320 ≤ c) :
    1660 ≤ B ∧ 1624 ≤ m := by omega
end S779
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S780
def Cases (B P m : Nat) :=
  (1208 ≤ B ∧ 6 ≤ m) ∨ (1858 ≤ B ∧ 126 ≤ P+m) ∨ (1660 ≤ B ∧ 1624 ≤ m)
theorem join (B P m : Nat) (a : B ≤ 30*P+m) (h : Cases B P m) :
    1208 ≤ 30*P+m ∧ (30*P+m=1208 → 8 ≤ m ∧ P ≤ 40 ∧ B=1208) ∧
    (P=0 → 1208 ≤ m) ∧ (m ≤ 4 → 126 ≤ P+m) := by
  unfold Cases at h
  omega
end S780
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S781
theorem stable {α : Type} (T : α → α) (o : α) (a : T o=o)
    (h : ∀ x, T (T (T x))=T x) (x : α) (e : T (T x)=o) :
    T x=o := by rw [← h x,e,a]
theorem step {α : Type} (T : α → α) (o : α) (a : T o=o)
    (h : ∀ x, T (T (T x))=T x) (x : α) : T (T x)=o ↔ T x=o :=
  ⟨stable T o a h x,fun p => by rw [p,a]⟩
end S781
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S782
theorem multiply (t : Int) :
    (t-7)*(t*t*t+7*(t*t)-120*t-456)=t*t*t*t-169*(t*t)+384*t+3192 := by
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_left_comm t 7,Int.mul_left_comm t 120]
  omega
theorem remaining (k h a : Nat) (p : 2*k+h+a=1520) :
    a=1520-2*k-h ∧ 2*k+h ≤ 1520 := by omega
end S782
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S783
theorem constants :
    (6*185250-803*3250 : Int) = -1498250 ∧
    (6*289+111*7-803*3 : Int)=102 ∧
    1286*1286=1653796 ∧ 289+108=313+84 ∧
    185250+36*3250=302250 := by decide
theorem charges (m k S T : Int)
    (a : S+1653796*m+4964178*k=3346622500)
    (b : T+169*m+313*k=302250) :
    S+24*T=3353876500-1657852*m-4971690*k := by omega
end S783
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S784
theorem cap (m k r U S : Int)
    (a : r+m+3*k=3250) (h : r ≤ 1230)
    (b : U= -1498250+1286*m-102*k)
    (c : S+1653796*m+4964178*k=3346622500)
    (p : 0 ≤ S+120*U+3600*r) : k ≤ 297 := by omega
end S784
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S785
theorem margin : 4*31329*10839=36714*36714+10382328 ∧
    4374*56=3024*81 ∧ 4374+3024=2800+4598 ∧
    177*177=31329 ∧ 2*177*79+8748=36714 ∧
    79*79+4598=10839 := by decide
theorem clear (x y : Int)
    (a : 0 ≤ (62658*x-36714*y)*(62658*x-36714*y))
    (b : 0 ≤ y*y) :
    0 ≤ 31329*(x*x)-36714*(x*y)+10839*(y*y) := by
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm x 62658,
    Int.mul_left_comm y 62658,Int.mul_left_comm x 36714,Int.mul_left_comm y 36714,
    Int.mul_comm y x] at a
  omega
end S785
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S786
theorem ends :
    10*98^2 ≥ 28000+4374*7 ∧ 10*263^2 ≥ 28000+4374*35 ∧
    240*28^2 ≥ 28000+4374*35 ∧ 240*32^2 ≥ 28000+4374*42 ∧
    79^2 ≥ 2800+3024 ∧ 25*10 ≤ 36*7 := by decide
end S786
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S787
theorem restore (k r h a J S T : Int) (p : 0 ≤ h)
    (e : 2*k+h+a=1520) (w : 2800*(r-h)+3024*a ≤ J)
    (z : S+24*T=J+6241*h) :
    2800*r+3024*(1520-2*k)+417*h ≤ S+24*T ∧
    2800*r+3024*(1520-2*k) ≤ S+24*T := by omega
end S787
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S788
inductive Packet (r : Int) : Prop where
  | full (z : Int) (a : r+4*z=3250) (b : 31418*z ≤ 14355250)
  | one (m : Int) (a : m+r=3250) (b : 40043584*m ≤ 65646672000)
  | three (m : Int) (a : m+r=3250) (b : 30206016*m ≤ 57015504000)
  | seven (m k U S T : Int) (a : m+3*k+r=3250)
      (u : U= -1498250+1286*m-102*k)
      (b : S+1653796*m+4964178*k=3346622500)
      (t : T+169*m+313*k=302250)
      (p : 0 ≤ S+120*U+3600*r)
      (d : 2800*r+3024*(1520-2*k) ≤ S+24*T)
theorem rankFloor (r : Int) (h : Packet r) : 1231 ≤ r := by
  cases h with
  | seven m k U S T a u b t p d =>
    by_cases l : r ≤ 1230
    · have c : k ≤ 297 := by omega
      omega
    · omega
  | _ => omega
theorem support (r c j : Int) (h : Packet r) (a : r ≤ 2*c)
    (b : r ≤ 3*j) : 616 ≤ c ∧ 411 ≤ j := by
  have l := rankFloor r h
  omega
end S788
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S789
theorem cuts : ∀ i : Fin 1324, 13 ≤ i.val →
    let a := i.val
    let b := 2647-a
    225*((3250-a)*(3250-b)) < 13225*(a*b) := by decide +kernel
theorem prefixSize (a b : Nat) (p : a < 13) (q : b < 13)
    (h : 13 ≤ a+b) : 13 ≤ a+b ∧ a+b ≤ 24 ∧ 13 ≤ 2647-(a+b) := by omega
theorem cover (y z : Nat) (p : y ≤ 603 → z ≤ 12)
    (q : 616 ≤ y+z) : 604 ≤ y := by omega
end S789
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S790
theorem cancel (c e : Int) :
    3250*(56*c-e+c*c)-3249*(c*c)=182000*c+c*c-3250*e := by omega
theorem saving (c : Int) :
    64*(c*(3250-c))-(182000+c)*c=c*(26000-65*c) := by
  simp only [Int.mul_sub,Int.add_mul,Int.mul_assoc,Int.mul_left_comm c 65]
  omega
def p (v u c : Nat) := v+(182000+c)*c+2*u*c
theorem monotone (v u c D : Nat) (a : c ≤ D) : p v u c ≤ p v u D := by
  have b := Nat.mul_le_mul (Nat.add_le_add_left a 182000) a
  have e := Nat.mul_le_mul_left (2*u) a
  unfold p
  omega
end S790
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S791
def choose (s : Nat) := if s ≤ 1938 then 9 else if s ≤ 2049 then 7 else if s ≤ 2118 then 6 else 5
def budget (s k : Nat) := min s (min ((4456-s)/k) (4*(2228-s)/(k-3)))
def valid (s : Nat) : Bool :=
  let k := choose s
  let V := 64*s*(3250-s)
  let g := 3250*(57-k)-57*s
  let D := 3250*V/(V+g*g)
  let y := 604-budget s k
  let p := V+(56*3250+D)*D+2*(3250*(k-1)+s)*D
  let R := 3250*(56-k)-57*(s+D)
  let N := R*y+3250*604*(k-3)-3250*(4*(2228-s)+(k-4)*D)
  decide (4 ≤ k ∧ k ≤ 9 ∧ 0 < g ∧ 2*D ≤ 3250 ∧ 0 < y ∧
    0 < R ∧ 0 < N ∧ N ≤ y*R+y*R ∧ y*(3250-y)*p < N*N)
theorem scan : ∀ i : Fin 2229, valid i.val = true := by decide +kernel
end S791
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S792
def W (s x : Nat) := 3250*(4*s+x)-(2*s+x)*(2*s+x)
def G (s x k : Nat) := 3250*(233-4*k)-115*(2*s+x)
def fails (s x k : Nat) : Prop :=
  225*(3250-x)*W s x < x*(G s x k*G s x k)
theorem variance (s t x : Nat) (h : s ≤ t) (b : 2*t+x ≤ 3250) :
    W s x ≤ W t x := by
  let v := 2*s+x
  let w := 2*t+x
  have p : w*w ≤ v*v+6500*(w-v) := by
    calc
      w*w = (v+(w-v))*(v+(w-v)) := by
        rw [Nat.add_sub_of_le (show v ≤ w by unfold v w; omega)]
      _ = v*v+(v+(v+(w-v)))*(w-v) := by
        simp only [Nat.add_mul, Nat.mul_add,Nat.mul_comm (w-v) v]
        omega
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _
        (show v+(v+(w-v)) ≤ 6500 by unfold v w; omega)) _
  unfold v w at p
  unfold W
  omega
theorem back (s t x k : Nat) (a : s ≤ t) (b : 2*t+x ≤ 3250)
    (p : fails t x k) : fails s x k := by
  have c : G t x k ≤ G s x k := by unfold G; omega
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (variance s t x a b))
    (Nat.lt_of_lt_of_le p (Nat.mul_le_mul_left x (Nat.mul_le_mul c c)))
end S792
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S793
theorem order (s x : Nat) (a : s ≤ 1135) (b : x < 180) :
    1936 ≤ 3250-s-x := by omega
theorem tree (k : Nat) (a : 13 ≤ k) : 170 ≤ 1+k+k*(k-1) := by
  have t := Nat.mul_le_mul a (show 12 ≤ k-1 by omega)
  omega
theorem connected (a b : Nat) (x : 170 ≤ a) (y : a ≤ b)
    (z : 1936 ≤ a+b) (h : 13225*(a*b) ≤ 225*((3250-a)*(3250-b))) : False := by
  have c := Nat.mul_le_mul x (show 968 ≤ b by omega)
  have d := Nat.mul_le_mul (show 3250-a ≤ 3080 by omega)
    (show 3250-b ≤ 2282 by omega)
  omega
end S793
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S794
theorem tailBound (s j x h R X : Nat) (a : x < X) (b : h ≤ j)
    (c : 1231 ≤ R) (d : R ≤ s+x+h) :
    max s (1232-X) ≤ s+j := by omega
theorem combine (s l a b c d i j k u : Nat) (p : l ≤ s)
    (A : max s (1232-a) ≤ s+i) (B : max s (1232-b) ≤ s+j)
    (C : max s (1232-c) ≤ s+k) (D : max s (1232-d) ≤ s+u) :
    max l (1232-a)+max l (1232-b)+max l (1232-c)+max l (1232-d)
      ≤ 4*s+i+j+k+u := by
  have q (x : Nat) : max l x ≤ max s x := Nat.max_le.mpr
    ⟨Nat.le_trans p (Nat.le_max_left s x),Nat.le_max_right s x⟩
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (q _) (q _)) (q _)) (q _))
      (Nat.le_trans (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add A B) C) D) (by omega))
end S794
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S795
def test (t x k : Nat) : Prop :=
  let v := 2*t+x
  let G := 3250*(233-4*k)-115*v
  x ≤ 180 ∧ v ≤ 3250 ∧
    225*(3250-x)*(3250*(4*t+x)-v*v) < x*(G*G)
instance (t x k : Nat) : Decidable (test t x k) := by unfold test; infer_instance
def good (l t a b c d : Nat) : Prop :=
  t ≤ 1135 ∧ test t a 13 ∧ test t b 16 ∧ test t c 19 ∧ test t d 22 ∧
  4532 ≤ max l (1232-a)+max l (1232-b)+max l (1232-c)+max l (1232-d)
instance (l t a b c d : Nat) : Decidable (good l t a b c d) := by
  unfold good
  infer_instance
theorem selectRow (s : Nat) (h : s < 1133) :
    ∃ l t a b c d, l ≤ s ∧ s ≤ t ∧ good l t a b c d := by
  by_cases p : s ≤ 1080
  · exact ⟨0,1080,61,78,105,152,by omega,p,by decide +kernel⟩
  by_cases q : s ≤ 1081
  · exact ⟨1081,1081,61,78,106,153,by omega,q,by decide +kernel⟩
  by_cases r : s ≤ 1084
  · exact ⟨1082,1084,61,79,106,154,by omega,r,by decide +kernel⟩
  by_cases u : s ≤ 1088
  · exact ⟨1085,1088,62,80,107,156,by omega,u,by decide +kernel⟩
  by_cases v : s ≤ 1095
  · exact ⟨1089,1095,62,81,109,159,by omega,v,by decide +kernel⟩
  by_cases w : s ≤ 1110
  · exact ⟨1096,1110,64,83,113,167,by omega,w,by decide +kernel⟩
  exact ⟨1111,1135,67,88,120,180,by omega,by omega,by decide +kernel⟩
end S795
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S796
def tails (r : Nat) := (if 13 ≤ r then 1 else 0)+(if 16 ≤ r then 1 else 0)+
  (if 19 ≤ r then 1 else 0)+(if 22 ≤ r then 1 else 0)
theorem threshold (r : Nat) : 0 < tails r → 10+3*tails r ≤ r := by
  unfold tails
  split <;> split <;> split <;> split <;> omega
theorem price (r c t : Nat) (u : r ≤ 3*t+c) (b : 0 < r → c=0 → 4 ≤ t) :
    (if 0 < r then 12 else 0)+3*tails r+
      (if 0 < tails r ∧ 0 < c then 6 else 0) ≤
    3*t+(if 0 < c then 12 else 0)+(c-4) := by
  have p := threshold r
  repeat' first | split | omega
end S796
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S797
theorem total (P d a z U F : Nat) (f : 4532 ≤ F) (h : a ≤ d)
    (u : U ≤ 4*(d-a)) (p : 3*F+6*z ≤ 30*P+12*a+U) :
    3*2266+3*z+4*(d-a) ≤ 3*(5*P+2*d) ∧ 2266 ≤ 5*P+2*d ∧
    (d=0 → 454 ≤ P) ∧ (5*P+2*d=2266 → z=0 ∧ a=d) := by omega
theorem tables (P d m b : Nat) (l : 2229 ≤ b)
    (h : 2*b+m ≤ 30*P+2*d) : 4458+m ≤ 30*P+2*d := by omega
end S797
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S798
def mass (L : List Int) := (L.map Int.natAbs).sum
def oddCount (L : List Int) := (L.map (fun i => i.natAbs%2)).sum
theorem losses (L : List Int) :
    L.sum.natAbs ≤ mass L ∧ mass L%2=L.sum.natAbs%2 ∧
    L.sum.natAbs%2 ≤ oddCount L ∧ oddCount L%2=L.sum.natAbs%2 := by
  induction L with
  | nil => decide
  | cons a L ih =>
    simp only [mass,oddCount,List.map_cons,List.sum_cons] at ih ⊢
    omega
theorem triple (A F C J D d m : Nat) (a : 3*A=D+2*C) (b : 3*F=m+2*J)
    (p : m%2=0) (q : A%2=F%2) (u : 2*d ≤ D+m) :
    2*d+2*C ≤ 3*A+m ∧ m+2*J=3*F ∧ F%2=0 ∧ A%2=0 := by omega
end S798
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S799
theorem odd (P B m J F : Nat) (p : 1208 ≤ B) (q : B ≤ 30*P+m)
    (r : 3*F=m+2*J) (e : F%2=0) :
    1208+2*J ≤ 30*P+3*F ∧
    (P=0 → 404 ≤ F ∧ (F=404 → 1208 ≤ m ∧ m ≤ 1212 ∧ J ≤ 2) ∧
      (1660 ≤ B → 554 ≤ F) ∧ (1858 ≤ B → 620 ≤ F)) := by omega
theorem even (P d m A C : Nat) (a : 4458+m ≤ 30*P+2*d)
    (b : 2*d+2*C ≤ 3*A+m) :
    4458+2*C ≤ 30*P+3*A ∧ (P=0 → 1486 ≤ A) ∧
    (P=0 → m=0 → A=1486 → C=0 ∧ d=2229) := by omega
end S799
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S800
def Branch (P d m b B : Nat) : Prop :=
  (0 < B ∧ 1208 ≤ B ∧ (m ≤ 4 → 1858 ≤ B ∧ 126 ≤ P+m)) ∨
  (B=0 ∧ 2229 ≤ b ∧ 4458+m ≤ 30*P+2*d ∧ 2266 ≤ 5*P+2*d)
theorem mainBound (P d m b B L : Nat) (p : Branch P d m b B)
    (a : b+L=30*P+d) (c : B ≤ b) (e : B ≤ 30*P+m) (n : m ≤ d)
    (zero : P=0 → m=B ∧ d=b) :
    1208+L ≤ 30*P+d ∧ (d=0 → 126 ≤ P) ∧
    (d=0 → B=0 → 454 ≤ P) ∧
    (30*P+d=1208 → B=1208 ∧ b=1208 ∧ L=0 ∧ m=d ∧ P ≤ 40) ∧
    (P=0 → 1208 ≤ m ∨ (m=0 ∧ 2229 ≤ d)) ∧
    (m ≤ 1207 → d ≤ 2228 → 0 < P) := by
  unfold Branch at p
  rcases p with h|h <;> omega
end S800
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

def Peeling (s j k : Nat) : Prop :=
  ∀ X, X ≤ 180 → ∃ x : Nat, (X ≤ x → ¬ S792.fails s X k) ∧
    (x < X → ∃ h r : Nat, h ≤ j ∧ S788.Packet (r:Int) ∧ r ≤ s+x+h)
theorem single (s j k t X : Nat) (h : s ≤ t) (p : Peeling s j k)
    (q : S795.test t X k) : max s (1232-X) ≤ s+j := by
  obtain ⟨a,b,c⟩ := q
  obtain ⟨x,l,u⟩ := p X a
  have nx : x < X := Nat.lt_of_not_ge (fun z => l z (S792.back s t X k h b c))
  obtain ⟨y,r,i,pack,rank⟩ := u nx
  have L := S788.rankFloor _ pack
  exact S794.tailBound s j x y r X nx i (by omega) rank

theorem four (s i j k u : Nat)
    (p : s < 1133 → Peeling s i 13 ∧ Peeling s j 16 ∧
      Peeling s k 19 ∧ Peeling s u 22) : 4532 ≤ 4*s+i+j+k+u := by
  by_cases r : s < 1133
  · obtain ⟨l,t,a,b,c,d,h,e,g⟩ := S795.selectRow s r
    obtain ⟨_,A,B,C,D,E⟩ := g
    obtain ⟨w,x,y,z⟩ := p r
    exact Nat.le_trans E (S794.combine s l a b c d i j k u h
      (single _ _ _ _ _ e w A) (single _ _ _ _ _ e x B)
      (single _ _ _ _ _ e y C) (single _ _ _ _ _ e z D))
  · omega

def EvenData (P d b : Nat) : Prop :=
  ∃ s i j k u z a L : Nat, s ≤ b ∧
    (b ≤ 2228 → ∃ x : Nat,
      let k := S791.choose s
      let V := 64*s*(3250-s)
      let g := 3250*(57-k)-57*s
      let D := 3250*V/(V+g*g)
      let y := 604-S791.budget s k
      let p := V+(56*3250+D)*D+2*(3250*(k-1)+s)*D
      let R := 3250*(56-k)-57*(s+D)
      let N := R*y+3250*604*(k-3)-3250*(4*(2228-s)+(k-4)*D)
      4 ≤ k → k ≤ 9 → 0 < g → 2*D ≤ 3250 → 0 < y → 0 < R → 0 < N →
      y ≤ x ∧ (N+R*(x-y))*(N+R*(x-y)) ≤ x*(3250-x)*p) ∧
    (s < 1133 → Peeling s i 13 ∧ Peeling s j 16 ∧
      Peeling s k 19 ∧ Peeling s u 22) ∧
    a ≤ d ∧ L ≤ 4*(d-a) ∧ 3*(4*s+i+j+k+u)+6*z ≤ 30*P+12*a+L

theorem even (P d b : Nat) (v : EvenData P d b) :
    2229 ≤ b ∧ 2266 ≤ 5*P+2*d := by
  obtain ⟨s,i,j,k,u,z,a,L,cap,tests,peel,c,t,q⟩ := v
  constructor
  · apply Nat.le_of_not_gt
    intro small
    obtain ⟨x,f⟩ := tests (by omega)
    have r : S791.valid s=true := S791.scan ⟨s,by omega⟩
    unfold S791.valid at r
    obtain ⟨r1,r2,r3,r4,r5,r6,r7,r8,r9⟩ := of_decide_eq_true r
    obtain ⟨lo,hi⟩ := f r1 r2 r3 r4 r5 r6 r7
    exact Nat.not_lt_of_le hi (propagate 3250 x _ _ _ _ r8 lo r5 r9)
  · exact (S797.total P d a z L _ (four _ _ _ _ _ peel) c t q).2.1

structure Inputs (s : List Table) (P : Nat) where
  copies : tot s Table.p=30*P
  parity : tot s oddE%2=0
  positive : 0 < tot s oddE → tot s oddE ≤ 1206 → S770.Record (tot s oddE)
  quiet : 0 < tot s oddE → tot s oddFix ≤ 4 →
    1858 ≤ tot s oddE ∧ 126 ≤ P+tot s oddFix
  spectral : tot s oddE=0 → EvenData P (tot s paid) (tot s bad)

theorem finalBound (s : List Table) (P : Nat) (v : Inputs s P) :
    1208+tot s loss ≤ 30*P+tot s paid ∧ (tot s paid=0 → 126 ≤ P) ∧
    (tot s paid=0 → tot s oddE=0 → 454 ≤ P) ∧
    (30*P+tot s paid=1208 → tot s oddE=1208 ∧ tot s bad=1208 ∧
      tot s loss=0 ∧ tot s oddFix=tot s paid ∧ P ≤ 40) ∧
    (P=0 → 1208 ≤ tot s oddFix ∨ (tot s oddFix=0 ∧ 2229 ≤ tot s paid)) ∧
    (tot s oddFix ≤ 1207 → tot s paid ≤ 2228 → 0 < P) := by
  obtain ⟨cp,pr,od,quiet,ev⟩ := v
  obtain ⟨a,b,c,d⟩ := aggregate s
  rw [cp] at a c d
  apply S800.mainBound _ _ _ _ _ _ _ a b c (nested s)
  · intro h
    exact emptyLedger s (by omega)
  · by_cases h : tot s oddE=0
    · obtain ⟨lo,hi⟩ := even _ _ _ (ev h)
      exact Or.inr ⟨h,lo,S797.tables _ _ _ _ lo (d h),hi⟩
    · have l : 0 < tot s oddE := by omega
      exact Or.inl ⟨l,S770.floor _ l pr od,quiet l⟩

#print axioms aggregate
#print axioms emptyLedger
#print axioms S770.floor
#print axioms S788.rankFloor
#print axioms S791.scan
#print axioms four
#print axioms even
#print axioms finalBound
end Bridge
