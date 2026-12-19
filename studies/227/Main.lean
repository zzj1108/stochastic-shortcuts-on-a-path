import Std
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Residue
variable {V W : Type}
def S (l : List V) (f : V → Int) := (l.map f).sum
theorem add (l : List V) (f g : V → Int) :
    S l (fun i => f i + g i) = S l f + S l g := by
  induction l with
  | nil => simp [S]
  | cons i l ih => simp only [S,List.map_cons,List.sum_cons] at *; omega
theorem sub (l : List V) (f g : V → Int) :
    S l (fun i => f i - g i) = S l f - S l g := by
  induction l with
  | nil => simp [S]
  | cons i l ih => simp only [S,List.map_cons,List.sum_cons] at *; omega
theorem scale (l : List V) (a : Int) (f : V → Int) :
    S l (fun i => a * f i) = a * S l f := by
  induction l with
  | nil => simp [S]
  | cons i l ih => simp only [S,List.map_cons,List.sum_cons] at *; rw [Int.mul_add,ih]
theorem right (l : List V) (f : V → Int) (a : Int) :
    S l (fun i => f i * a) = S l f * a := by
  simp only [Int.mul_comm _ a,scale]
theorem swap (l : List V) (r : List W) (f : V → W → Int) :
    S l (fun i => S r (f i)) = S r (fun j => S l (fun i => f i j)) := by
  induction l with
  | nil =>
    have h : S r (fun _ => 0) = 0 := by
      induction r with
      | nil => rfl
      | cons i r ih => simpa [S] using ih
    exact h.symm
  | cons i l ih =>
    change S r (f i) + S l (fun i => S r (f i)) =
      S r (fun j => f i j + S l (fun i => f i j))
    rw [add, ih]
theorem mono (l : List V) (f g : V → Int) (h : ∀ i ∈ l, f i ≤ g i) :
    S l f ≤ S l g := by
  induction l with
  | nil => exact Int.le_refl _
  | cons i l ih =>
    exact Int.add_le_add (h i (by simp)) (ih (fun x hx => h x (by simp [hx])))
theorem constant (l : List V) (a : Int) : S l (fun _ => a) = (l.length:Int)*a := by
  induction l with
  | nil => simp [S]
  | cons i l ih =>
    change a+S l (fun _ => a) = _
    rw [ih,List.length_cons,Int.natCast_add,Int.add_mul]; simp [Int.add_comm]
theorem nn (l : List V) (f : V → Int) (h : ∀ i ∈ l, 0 ≤ f i) : 0 ≤ S l f := by
  have := mono l (fun _ => 0) f h
  simpa [constant] using this
theorem term (l : List V) (f : V → Int) (h : ∀ i ∈ l, 0 ≤ f i)
    (i : V) (hi : i ∈ l) : f i ≤ S l f := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    have u := h a (by simp)
    have v : ∀ x ∈ l, 0 ≤ f x := fun x hx => h x (by simp [hx])
    change f i ≤ f a + S l f
    rcases List.mem_cons.mp hi with he | he
    · rw [he]; have := nn l f v; omega
    · have := ih v he; omega
def bit (p : Prop) [Decidable p] : Int := if p then 1 else 0
open scoped Classical
noncomputable section
def eqI (i j : V) : Int := if i=j then 1 else 0
structure Universe (V : Type) where
  ls : List V
  all : ∀ i, i ∈ ls
  distinct : ls.Nodup
theorem deltaAux (l : List V) (n : l.Nodup) (x : V) (f : V → Int) :
    S l (fun i => eqI x i * f i) = if x ∈ l then f x else 0 := by
  induction l with
  | nil => simp [S]
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp n
    change eqI x i*f i + S l (fun j => eqI x j*f j) = _
    rw [ih b]
    by_cases e : x=i
    · subst x; simp [eqI,a]
    · simp [eqI,e]
theorem delta (u : Universe V) (i : V) (f : V → Int) :
    S u.ls (fun j => eqI i j * f j) = f i := by
  simpa [u.all i] using deltaAux u.ls u.distinct i f
def prod (u : Universe V) (A B : V → V → Int) (i j : V) :=
  S u.ls (fun k => A i k * B k j)
theorem assoc (u : Universe V) (A B C : V → V → Int) (i j : V) :
    prod u (prod u A B) C i j = prod u A (prod u B C) i j := by
  unfold prod
  simp only [← right, ← scale,Int.mul_assoc]
  rw [swap]
theorem extSum (u : Universe V) (f g : V → Int) (h : ∀ i, f i ≤ g i)
    (e : S u.ls f = S u.ls g) : f=g := by
  funext x
  have w := term u.ls (fun i => g i-f i)
    (by intro i _; change 0 ≤ g i-f i;have := h i;omega) x (u.all x)
  rw [sub] at w
  change g x-f x ≤ _ at w
  have := h x
  omega
theorem deltaOne (u : Universe V) (x : V) : S u.ls (eqI x)=1 := by
  simpa only [Int.mul_one] using delta u x (fun _ => 1)
theorem pick (u : Universe V) (f : V → Int) (b : ∀ x, f x=0 ∨ f x=1)
    (h : 0 < S u.ls f) : ∃ x, f x=1 := by
  apply Classical.byContradiction
  intro n
  have e : f = fun _ => 0 := by
    funext x; exact (b x).resolve_right (fun hx => n ⟨x,hx⟩)
  rw [e,constant] at h
  omega
theorem two (u : Universe V) (f : V → Int) (b : ∀ x, f x=0 ∨ f x=1)
    (h : 1 < S u.ls f) : ∃ x y, x ≠ y ∧ f x=1 ∧ f y=1 := by
  obtain ⟨x,hx⟩ := pick u f b (by omega)
  apply Classical.byContradiction
  intro n
  have le : ∀ i, f i ≤ eqI x i := by
    intro i
    by_cases e : x=i
    · subst i; simp [eqI,hx]
    · have t := (b i).resolve_right (fun hi => n ⟨x,i,e,hx,hi⟩)
      simp [eqI,e,t]
  have a := mono u.ls f (eqI x) (fun i _ => le i)
  rw [deltaOne] at a
  omega
theorem atLeastTwo (u : Universe V) (f : V → Int) (h : ∀ x, 0≤f x)
    (i j : V) (d : i ≠ j) (a : f i=1) (b : f j=1) : 2≤S u.ls f := by
  have t := mono u.ls (fun k => eqI i k + eqI j k) f (by
    intro k _
    by_cases e : i=k
    · subst k; simp [eqI,a,Ne.symm d]
    by_cases l : j=k
    · subst k; simp [eqI,d,b]
    simp [eqI,e,l,h k])
  rw [add,deltaOne,deltaOne] at t
  exact t

structure Frame (V W : Type) where
  v : Universe V
  w : Universe W
  size : v.ls.length=2352
  U : V → W → Int
  T : V → W → Int
  ub : ∀ i x, U i x=0 ∨ U i x=1
  tb : ∀ i x, T i x=0 ∨ T i x=1
  width : ∀ i, S w.ls (U i)=17
  target : ∀ i, S w.ls (T i)=680
  load : ∀ i, S w.ls (fun x => U i x*S v.ls (fun j => U j x))=768
namespace Frame
variable (f : Frame V W)
def H (i j : V) := S f.w.ls (fun x => f.U i x*f.U j x)
def eligible (i j : V) := ∀ x, f.U j x=1 → f.T i x=1
theorem rowH (i : V) : S f.v.ls (f.H i)=768 := by
  unfold H;rw [swap];simp only [scale];exact f.load i
theorem shared (j k : V) (x : W) (a : f.U j x=1) (b : f.U k x=1) :
    1≤f.H j k := by
  have h := term f.w.ls (fun y => f.U j y*f.U k y) (by
    intro y _;rcases f.ub j y with u|u <;> rcases f.ub k y with v|v <;> simp [u,v]) x (f.w.all x)
  simpa [H,a,b] using h
structure Graph (V : Type) where
  A : V → V → Int
  bitA : ∀ i j, A i j=0 ∨ A i j=1
  sym : ∀ i j, A i j=A j i
  diag : ∀ i, A i i=0
variable (g : Graph V)
def d (i : V) := S f.v.ls (g.A i)
def mass := S f.v.ls (f.d g)
def D := 94080-f.mass g
def variance := S f.v.ls (fun i => (40-f.d g i)*(40-f.d g i))
def slack (i j : V) := 56*eqI i j+1-f.H i j-g.A i j-
  S f.v.ls (fun k => g.A i k*g.A j k)
def mixed (i : V) (x : W) := S f.v.ls (fun j => g.A i j*f.U j x)
def Pack := (∀ i j, 0≤f.slack g i j) ∧ (∀ i j, g.A i j=1 → f.eligible i j)
def Full := (∀ i j, f.slack g i j=0) ∧ (∀ i x, f.mixed g i x=f.T i x) ∧
  ∀ i, f.d g i=40
theorem col (i : V) : S f.v.ls (fun j => g.A j i)=f.d g i := by
  unfold d;congr 1;funext j;exact g.sym _ _
theorem rowSlack (i : V) :
    S f.v.ls (f.slack g i)=1640-f.d g i-S f.v.ls (fun k => g.A i k*f.d g k) := by
  unfold slack
  rw [sub,sub,sub,add,scale,deltaOne,constant,f.rowH,swap]
  simp only [scale,f.col,f.size,d];omega
theorem total :
    S f.v.ls (fun i => S f.v.ls (f.slack g i))+f.variance g=81*f.D g := by
  have id : ∀ i, (40-f.d g i)*(40-f.d g i)=1600-80*f.d g i+f.d g i*f.d g i := by
    intro i;simp only [Int.sub_mul,Int.mul_sub];omega
  simp only [f.rowSlack,sub,constant,variance,id,add,scale]
  rw [swap f.v.ls f.v.ls (fun i k => g.A i k*f.d g k)]
  simp only [right,f.col,f.size,D,mass];omega
theorem posSq {x : Int} (b : x≠0) : 0<x*x := by
  by_cases l : 0<x
  · exact Int.mul_pos l l
  have z := Int.mul_pos (show 0< -x by omega) (show 0< -x by omega)
  simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using z
theorem square (x : Int) : 0≤x*x := by
  by_cases b : x=0
  · simp [b]
  have := posSq b;omega
theorem nonneg : 0≤f.variance g :=
  nn _ _ (fun _ _ => square _)
theorem bound (p : ∀ i j, 0≤f.slack g i j) : f.mass g≤94080 := by
  have z := nn f.v.ls (fun i => S f.v.ls (f.slack g i))
    (fun i _ => nn _ _ (fun j _ => p i j))
  have := f.nonneg g;have h := f.total g;unfold D at h;omega
theorem rigid (p : ∀ i j, 0≤f.slack g i j) (m : 94080≤f.mass g) :
    (∀ i j, f.slack g i j=0) ∧ ∀ i, f.d g i=40 := by
  have a := nn f.v.ls (fun i => S f.v.ls (f.slack g i))
    (fun i _ => nn _ _ (fun j _ => p i j))
  have := f.nonneg g;have h := f.total g;unfold D at h
  constructor
  · intro i j
    have t := term f.v.ls (fun i => S f.v.ls (f.slack g i))
      (fun i _ => nn _ _ (fun j _ => p i j)) i (f.v.all i)
    have := term f.v.ls (f.slack g i) (fun k _ => p i k) j (f.v.all j)
    dsimp only at t;have := p i j;omega
  · intro i
    have t := term f.v.ls (fun i => (40-f.d g i)*(40-f.d g i))
      (fun _ _ => square _) i (f.v.all i)
    dsimp only at t;change _ ≤ f.variance g at t
    by_cases b : 40-f.d g i=0
    · omega
    · have := posSq b;omega
theorem atMost (p : f.Pack g) (i : V) (x : W) : f.mixed g i x ≤ f.T i x := by
  let z := fun j => g.A i j*f.U j x
  have b : ∀ j, z j=0 ∨ z j=1 := by
    intro j;unfold z;rcases g.bitA i j with a|a <;> rcases f.ub j x with c|c <;> simp [a,c]
  have one : ∀ j, z j=1 → g.A i j=1 ∧ f.U j x=1 := by
    intro j;unfold z;rcases g.bitA i j with a|a <;> rcases f.ub j x with c|c <;> simp [a,c]
  change S f.v.ls z ≤ _
  by_cases e : 0<S f.v.ls z
  · obtain ⟨j,h⟩ := pick f.v z b e
    rw [p.2 i j (one j h).1 x (one j h).2]
    apply Int.le_of_not_gt;intro q
    obtain ⟨u,v,n,r,s⟩ := two f.v z b q
    have sh := f.shared u v x (one u r).2 (one v s).2
    have a := term f.v.ls (fun k => g.A u k*g.A v k) (by
      intro k _;rcases g.bitA u k with l|l <;> rcases g.bitA v k with y|y <;> simp [l,y]) i (f.v.all i)
    dsimp only at a;rw [g.sym u i,g.sym v i,(one u r).1,(one v s).1] at a
    have c := p.1 u v;unfold slack at c;rw [show eqI u v=0 from if_neg n] at c
    have := g.bitA u v;omega
  · have := f.tb i x;omega
theorem mixedMass (i : V) : S f.w.ls (f.mixed g i)=17*f.d g i := by
  unfold mixed;rw [swap];simp only [scale,f.width,right,d,Int.mul_comm 17]
theorem eligibleOf (a : ∀ i x, f.mixed g i x=f.T i x) (i j : V)
    (e : g.A i j=1) : f.eligible i j := by
  intro x h
  have t := term f.v.ls (fun k => g.A i k*f.U k x) (by
    intro k _;rcases g.bitA i k with l|l <;> rcases f.ub k x with y|y <;> simp [l,y]) j (f.v.all j)
  dsimp only at t;rw [e,h] at t;have := f.tb i x;have u := a i x;unfold mixed at u;omega
theorem criterion : f.Full g ↔ f.Pack g ∧ 94080≤f.mass g := by
  constructor
  · rintro ⟨s,a,b⟩
    refine ⟨⟨fun i j => by rw [s];omega,f.eligibleOf g a⟩,?_⟩
    unfold mass;rw [show f.d g=fun _ => 40 from funext b,constant,f.size];decide
  · rintro ⟨p,m⟩
    obtain ⟨s,dg⟩ := f.rigid g p.1 m
    refine ⟨s,fun i => ?_,dg⟩
    have z := extSum f.w (f.mixed g i) (f.T i) (f.atMost g p i)
      (by rw [f.mixedMass,dg,f.target];decide)
    exact fun x => congrFun z x
def deficit (i : V) := 40-f.d g i
def miss (i : V) (x : W) := f.T i x-f.mixed g i x
theorem missing (i : V) : S f.w.ls (f.miss g i)=17*f.deficit g i := by
  unfold miss deficit;rw [sub,f.target,f.mixedMass];omega
theorem cap (p : f.Pack g) (i : V) : 0≤f.deficit g i := by
  have a := nn f.w.ls (f.miss g i) (fun x _ => Int.sub_nonneg_of_le (f.atMost g p i x))
  rw [f.missing] at a;omega
theorem localSlack (i : V) : S f.v.ls (f.slack g i) =
    41*f.deficit g i+S f.v.ls (fun j => g.A i j*f.deficit g j) := by
  rw [f.rowSlack];simp only [deficit,Int.mul_sub,sub,right,d];omega
theorem hereditary (h : Graph V) (p : f.Pack g) (l : ∀ i j, h.A i j≤g.A i j) :
    f.Pack h := by
  constructor
  · intro i j
    have a := mono f.v.ls (fun k => h.A i k*h.A j k) (fun k => g.A i k*g.A j k)
      (fun k _ => Int.le_trans
        (Int.mul_le_mul_of_nonneg_right (l i k) (by have := h.bitA j k;omega))
        (Int.mul_le_mul_of_nonneg_left (l j k) (by have := g.bitA i k;omega)))
    have b := p.1 i j;have := l i j;unfold slack at b ⊢;omega
  · intro i j e;exact p.2 i j (by have := l i j;have := g.bitA i j;omega)
theorem extendTest (h : Graph V) (l : ∀ i j, g.A i j≤h.A i j) :
    f.Full h ↔ f.Pack g ∧ f.Pack h ∧ f.D h=0 := by
  rw [f.criterion];unfold D
  constructor
  · rintro ⟨p,m⟩;have := f.bound h p.1
    exact ⟨f.hereditary h g p l,p,by omega⟩
  · rintro ⟨_,p,m⟩;exact ⟨p,by omega⟩
def mv {K L : Type} (s : List L) (M : K → L → Int) (v : L → Int) (i : K) :=
  S s (fun j => M i j*v j)
def act (v : V → Int) := mv f.v.ls g.A v
def Q (i j : V) := 56*eqI i j+1-f.H i j
def offset (v : V → Int) (w : W → Int) (i : V) := v i-mv f.w.ls f.U w i
def value (v : V → Int) (w : W → Int) :=
  S f.v.ls (fun i => v i*(mv f.v.ls f.Q v i-mv f.w.ls f.T w i))
theorem adjoint (v z : V → Int) :
    S f.v.ls (fun i => v i*f.act g z i)=S f.v.ls (fun i => f.act g v i*z i) := by
  unfold act mv;simp only [← scale,← right]
  rw [swap];congr 1;funext i;congr 1;funext j
  rw [g.sym j i,← Int.mul_assoc,Int.mul_comm (v j)]
theorem product {K : Type} (l : List K) (M : V → K → Int) (v : K → Int) (i : V) :
    f.act g (mv l M v) i=S l (fun j => S f.v.ls (fun k => g.A i k*M k j)*v j) := by
  unfold act mv;simp only [← scale,← right,Int.mul_assoc];rw [swap]
theorem quadratic (h : f.Full g) (v : V → Int) (i : V) :
    mv f.v.ls f.Q v i=f.act g (f.act g v) i+f.act g v i := by
  have e : ∀ j, f.Q i j=S f.v.ls (fun k => g.A i k*g.A k j)+g.A i j := by
    intro j
    have u := h.1 i j;unfold slack at u
    have a : (fun k => g.A i k*g.A k j)=(fun k => g.A i k*g.A j k) := by
      funext k;rw [g.sym k j]
    rw [a];unfold Q;omega
  change _=f.act g (mv f.v.ls g.A v) i+_
  rw [f.product];simp only [act,mv,e,Int.add_mul,add]
theorem transport (h : f.Full g) (w : W → Int) (i : V) :
    mv f.w.ls f.T w i=f.act g (mv f.w.ls f.U w) i := by
  rw [f.product];have e : ∀ j, f.T i j=f.mixed g i j := fun j => (h.2.1 i j).symm
  simp only [mv,e,mixed]
theorem identity (h : f.Full g) (v : V → Int) (w : W → Int) :
    f.value v w=S f.v.ls (fun i => f.act g v i*(f.act g v i+f.offset v w i)) := by
  unfold value offset
  simp only [f.quadratic g h,f.transport g h,Int.mul_sub,Int.mul_add,sub,add]
  rw [f.adjoint g v (f.act g v),f.adjoint g v v,f.adjoint g v (mv f.w.ls f.U w)];omega
theorem adjacent (x a : Int) : (2*a+1)*x-a*(a+1)≤x*x := by
  by_cases l : x≤a
  · have z := Int.mul_nonneg (show 0≤a-x by omega) (show 0≤a+1-x by omega)
    simp only [Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add,Int.mul_assoc] at z ⊢
    rw [Int.mul_comm x a] at z;omega
  · have z := Int.mul_nonneg (show 0≤x-a by omega) (show 0≤x-(a+1) by omega)
    simp only [Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add,Int.mul_assoc] at z ⊢
    rw [Int.mul_comm x a] at z;omega
def cost (b y : Int) := y*(y+b)
def centered (b z : Int) := -1≤2*z+b ∧ 2*z+b≤1
theorem excess (b y z : Int) (l : centered b z) :
    0≤cost b y-cost b z ∧
    (cost b y=cost b z → y=z ∨ (y=z+1 ∧ 2*z+b= -1) ∨ (y=z-1 ∧ 2*z+b=1)) := by
  have id : cost b y-cost b z=(y-z)*(y-z)+(y-z)*(2*z+b) := by
    simp only [cost,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_left_comm y 2,Int.mul_left_comm z 2]
    rw [Int.mul_comm z y];omega
  unfold centered at l
  have p := adjacent (y-z) 0
  have q := adjacent (y-z) (-1)
  have u := adjacent (y-z) 1
  have r := adjacent (y-z) (-2)
  have a : 2*z+b= -1 ∨ 2*z+b=0 ∨ 2*z+b=1 := by omega
  rcases a with a|a|a <;> rw [a] at id <;> omega
def floorSum (v : V → Int) (w : W → Int) (z : V → Int) :=
  S f.v.ls (fun i => cost (f.offset v w i) (z i))
def residual (v : V → Int) (w : W → Int) (z : V → Int) :=
  f.value v w-f.floorSum v w z
def valid (v : V → Int) (w : W → Int) (z : V → Int) :=
  ∀ i, centered (f.offset v w i) (z i)
variable {g} {v : V → Int} {w : W → Int} {z : V → Int}
theorem residueSum (h : f.Full g) :
    f.residual v w z=S f.v.ls (fun i =>
      cost (f.offset v w i) (f.act g v i)-cost (f.offset v w i) (z i)) := by
  unfold residual floorSum;rw [f.identity g h,sub];rfl
theorem obstruction (h : f.Full g) (a : f.valid v w z) : 0≤f.residual v w z := by
  rw [f.residueSum h];exact nn _ _ (fun i _ => (excess _ _ _ (a i)).1)
theorem window (h : f.Full g) (a : f.valid v w z) (i : V) :
    cost (f.offset v w i) (f.act g v i)-cost (f.offset v w i) (z i) ≤
      f.residual v w z := by
  rw [f.residueSum h]
  exact term _ _ (fun j _ => (excess _ _ _ (a j)).1) i (f.v.all i)
theorem pin (h : f.Full g) (a : f.valid v w z) (r : f.residual v w z=0)
    (i : V) (b : 2*z i+f.offset v w i=0) : f.act g v i=z i := by
  have t := f.window h a i
  have e := excess (f.offset v w i) (f.act g v i) (z i) (a i)
  have := e.2 (by omega);omega
theorem probe (_h : f.Full g) (j i : V) : f.act g (eqI j) i=g.A i j := by
  unfold act mv
  simp only [Int.mul_comm _ (eqI j _),delta]
def separates := ∀ i j, ∃ (w : W → Int) (z : V → Int),
  f.valid (eqI j) w z ∧ f.residual (eqI j) w z=0 ∧ 2*z i+f.offset (eqI j) w i=0
theorem global (a : f.separates) {b : Graph V} (h : f.Full g) (k : f.Full b) :
    g.A=b.A := by
  funext i j;obtain ⟨w,z,s,t,u⟩ := a i j
  rw [← f.probe h j i,← f.probe k j i,f.pin h s t i u,f.pin k s t i u]
def centeredAll (v : V → Int) (w : W → Int) (z : V → Int) :=
  ∀ i, 2*z i+f.offset v w i=0
theorem exactSquares (h : f.Full g) (c : f.centeredAll v w z) :
    f.residual v w z=S f.v.ls (fun i => (f.act g v i-z i)*(f.act g v i-z i)) := by
  rw [f.residueSum h];congr 1;funext i
  have e : f.offset v w i= -(2*z i) := by have := c i;omega
  rw [e]
  simp only [cost,Int.mul_add,Int.mul_neg,Int.sub_mul,Int.mul_sub,
    Int.mul_left_comm (f.act g v i) 2,Int.mul_left_comm (z i) 2]
  rw [Int.mul_comm (z i) (f.act g v i)];omega
theorem pairBudget (h : f.Full g) {b : Graph V} (k : f.Full b) (c : f.centeredAll v w z) :
    S f.v.ls (fun i => (f.act g v i-f.act b v i)*(f.act g v i-f.act b v i)) ≤
      4*f.residual v w z := by
  have t := mono f.v.ls (fun i => (f.act g v i-f.act b v i)*(f.act g v i-f.act b v i))
    (fun i => 2*((f.act g v i-z i)*(f.act g v i-z i))+2*((f.act b v i-z i)*(f.act b v i-z i)))
    (by
      intro i _
      have u : ∀ x y a : Int, (x-y)*(x-y) ≤ 2*((x-a)*(x-a))+2*((y-a)*(y-a)) := by
        intro x y a
        have p := square (x+y-2*a)
        simp only [Int.mul_sub,Int.sub_mul,Int.add_mul,Int.mul_add,Int.mul_assoc,
          Int.mul_left_comm x 2,Int.mul_left_comm y 2,Int.mul_left_comm a 2] at p ⊢
        simp only [Int.mul_comm y x,Int.mul_comm a x,Int.mul_comm a y] at p ⊢;omega
      exact u _ _ _)
  rw [add,scale,scale,← f.exactSquares h c,← f.exactSquares k c] at t;omega
theorem noSecond (h : f.Full g) {b : Graph V} (k : f.Full b) (c : f.centeredAll v w z)
    (different : 0<S f.v.ls (fun i => (f.act g v i-f.act b v i)*(f.act g v i-f.act b v i))) :
    1≤f.residual v w z := by have := f.pairBudget h k c;omega
#print axioms identity
#print axioms obstruction
#print axioms window
#print axioms global
#print axioms exactSquares
#print axioms pairBudget
end Frame
end
end Residue
