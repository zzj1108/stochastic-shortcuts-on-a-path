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
end Frame
namespace Compression
variable (u : Universe V)
abbrev Vec (V : Type) := V → Int
def dot (x y : Vec V) := S u.ls (fun i => x i*y i)
def norm (x : Vec V) := dot u x x
def cut (a x : Vec V) (i : V) := norm u a*x i-dot u a x*a i
def energy (B : List (Vec V)) := S B (norm u)
def response (B : List (Vec V)) (x : Vec V) := S B (fun b => dot u x b*dot u x b)
def annihilates (L : List (Vec V)) (x : Vec V) := ∀ b ∈ L, dot u x b=0
theorem sym (x y : Vec V) : dot u x y=dot u y x := by
  unfold dot;congr 1;funext i;exact Int.mul_comm _ _
theorem nonneg (x : Vec V) : 0≤norm u x :=
  nn _ _ (fun _ _ => Frame.square _)
theorem zero (x : Vec V) (e : norm u x=0) (y : Vec V) : dot u y x=0 := by
  have z : ∀ i, x i=0 := by
    intro i
    have t := term u.ls (fun k => x k*x k) (fun _ _ => Frame.square _) i (u.all i)
    dsimp only at t;unfold norm dot at e
    by_cases b : x i=0
    · exact b
    · have := Frame.posSq b;omega
  simp [dot,z,constant]
theorem expand (a x y : Vec V) : dot u (cut u a x) y=
    norm u a*dot u x y-dot u a x*dot u a y := by
  simp only [dot,cut,Int.sub_mul,Int.mul_assoc,sub,scale]
theorem transfer (a x y : Vec V) : dot u (cut u a x) y=dot u x (cut u a y) := by
  rw [sym u x,expand,expand,sym u y x,Int.mul_comm (dot u a y)]
theorem kill (a x : Vec V) : dot u (cut u a x) a=0 := by
  rw [expand,sym u x a];unfold norm;rw [Int.mul_comm];omega
theorem pyth (a x : Vec V) : norm u (cut u a x)=
    norm u a*norm u a*norm u x-norm u a*(dot u x a*dot u x a) := by
  change dot u (cut u a x) (cut u a x)=_
  rw [expand,sym u a (cut u a x),kill,sym u x,expand,sym u a x,Int.mul_zero,Int.sub_zero,
    Int.mul_sub,← Int.mul_assoc];rfl
theorem projected (L : List (Vec V)) (a x : Vec V)
    (h : annihilates u (L.map (cut u a)) x) : annihilates u (a::L) (cut u a x) := by
  intro b e
  rcases List.mem_cons.mp e with r|r
  · subst b;exact kill _ _ _
  · rw [transfer];exact h _ (List.mem_map_of_mem r)
theorem join {X : Type} (l r : List X) (f : X → Int) :
    S (l++r) f=S l f+S r f := by
  induction l with
  | nil => simp [S]
  | cons a l ih => change f a+S (l++r) f=f a+S l f+_;rw [ih,Int.add_assoc]
theorem rep {X : Type} (n : Nat) (x : X) (f : X → Int) :
    S (List.replicate n x) f=n*f x := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [List.replicate_succ];change f x+S (List.replicate n x) f=_
    rw [ih,Int.natCast_add,Int.add_mul];simp [Int.add_comm]
theorem mapS {X Y : Type} (l : List X) (g : X → Y) (f : Y → Int) :
    S (l.map g) f=S l (fun x => f (g x)) := by simp [S,Function.comp_def]
def repair (a : Vec V) (B : List (Vec V)) (c : Int) :=
  B.map (cut u a) ++ List.replicate (c*norm u a).toNat a
theorem repairResponse (a x : Vec V) (B : List (Vec V)) {c : Int} (hc : 0≤c) :
    response u (repair u a B c) x=response u B (cut u a x)+c*norm u a*(dot u x a*dot u x a) := by
  unfold response repair
  rw [join,mapS,rep,Int.toNat_of_nonneg (Int.mul_nonneg hc (nonneg u a))]
  simp only [transfer u a x]
theorem trace (a : Vec V) (B : List (Vec V)) {c : Int} (hc : 0≤c) :
    energy u (repair u a B c) ≤ norm u a*norm u a*(energy u B+c) := by
  unfold energy repair;rw [join,mapS,rep,Int.toNat_of_nonneg (Int.mul_nonneg hc (nonneg u a))]
  have h := mono B (fun b => norm u (cut u a b)) (fun b => norm u a*norm u a*norm u b) (by
    intro b _;dsimp only;rw [pyth]
    have := Int.mul_nonneg (nonneg u a) (Frame.square (dot u b a));omega)
  rw [scale] at h
  rw [Int.mul_add,Int.mul_assoc c,Int.mul_comm c];omega
def Lower (B L : List (Vec V)) (c : Int) :=
  ∀ x, annihilates u L x → c*norm u x≤response u B x
theorem propagate {B L : List (Vec V)} {c : Int} (hc : 0≤c) (a : Vec V)
    (h : Lower u B (a::L) c) :
    Lower u (repair u a B c) (L.map (cut u a)) (norm u a*norm u a*c) := by
  intro x hx
  have p := h _ (projected u L a x hx)
  rw [pyth,Int.mul_sub,← Int.mul_assoc c (norm u a*norm u a),Int.mul_comm c (norm u a*norm u a),← Int.mul_assoc c (norm u a)] at p
  rw [repairResponse _ _ _ _ hc,Int.mul_assoc (norm u a*norm u a)]
  rw [Int.mul_assoc (norm u a*norm u a)] at p
  omega
theorem basis (B : List (Vec V)) {c : Int} (h : Lower u B [] c) :
    c*u.ls.length≤energy u B := by
  have q := mono u.ls (fun _ => c) (fun i => response u B (eqI i)) (by
    intro i _
    have z := h (eqI i) (by simp [annihilates])
    have a : norm u (eqI i)=1 := by unfold norm dot;rw [delta];simp [eqI]
    simpa [a] using z)
  have t : ∀ i b, dot u (eqI i) b=b i := fun i b => delta u i b
  simp only [constant,response,t] at q
  rw [swap,Int.mul_comm] at q;exact q
theorem codim {B L : List (Vec V)} {c : Int} (hc : 0≤c) (h : Lower u B L c) :
    c*((u.ls.length:Int)-L.length) ≤ energy u B := by
  cases hl : L with
  | nil => rw [hl] at h;simpa using basis u B h
  | cons a L =>
    rw [hl] at h
    rw [List.length_cons,Int.natCast_add,Int.natCast_one]
    by_cases b : norm u a=0
    · have z := codim (L:=L) hc (B:=B) (by
        intro x hx;apply h;intro y e;rcases List.mem_cons.mp e with r|r
        · subst y;exact zero u a b x
        · exact hx _ r)
      rw [Int.mul_sub,Int.mul_add,Int.mul_one];rw [Int.mul_sub] at z;omega
    · have d := Frame.posSq b
      have z := codim (Int.mul_nonneg (Int.le_of_lt d) hc) (propagate u hc a h)
      rw [List.length_map] at z
      have l := Int.le_trans z (trace u a B hc)
      rw [Int.mul_assoc (norm u a*norm u a)] at l
      have r := Int.le_of_mul_le_mul_left l d
      rw [Int.mul_sub,Int.mul_add,Int.mul_one];rw [Int.mul_sub] at r;omega
termination_by L.length
decreasing_by all_goals simp [hl]
#print axioms codim
end Compression
namespace Frame
open Compression
variable (f : Frame V W) (g : Graph V)
def cols := f.w.ls.map (fun w i => f.U i w)
def residualCol (P : V → W → Int) (j i : V) :=
  2*(2*g.A j i+eqI j i)-mv f.w.ls f.U (P j) i
def residuals (P : V → W → Int) := f.v.ls.map (f.residualCol g P)
theorem vanish (x : Vec V) (l : annihilates f.v f.cols x) (a : W → Int) :
    dot f.v x (mv f.w.ls f.U a)=0 := by
  unfold dot mv;simp only [← scale,← right]
  rw [swap]
  have z : ∀ w, S f.v.ls (fun i => x i*f.U i w)=0 := by
    intro w;exact l _ (List.mem_map_of_mem (f.w.all w))
  simp only [← Int.mul_assoc,right,z,Int.zero_mul,constant,Int.mul_zero]
theorem observed (x : Vec V) (l : annihilates f.v f.cols x) (P : V → W → Int) (j : V) :
    dot f.v x (f.residualCol g P j)=2*(2*f.act g x j+x j) := by
  have z := f.vanish x l (P j)
  unfold dot at z ⊢;unfold residualCol
  rw [show (fun i => x i*(2*(2*g.A j i+eqI j i)-mv f.w.ls f.U (P j) i)) =
    fun i => 2*(2*(g.A j i*x i)+eqI j i*x i)-x i*mv f.w.ls f.U (P j) i by
      funext i;rw [Int.mul_sub,Int.mul_left_comm (x i) 2,Int.mul_add,Int.mul_comm (x i) (2*_),Int.mul_comm (x i) (eqI j i),Int.mul_assoc]]
  rw [sub,scale,add,scale,delta,z,Int.sub_zero];rfl
theorem qker (x : Vec V) (l : annihilates f.v f.cols x) (i : V) :
    mv f.v.ls f.Q x i=56*x i+S f.v.ls x := by
  have z := f.vanish x l (f.U i)
  have t : S f.v.ls (fun j => f.H i j*x j)=0 := by
    have r : ∀ j, f.H i j=mv f.w.ls f.U (f.U i) j := by
      intro j;unfold H mv;congr 1;funext k;rw [Int.mul_comm]
    simp only [r,Int.mul_comm _ (x _)];exact z
  unfold mv Q;simp only [Int.sub_mul,Int.add_mul,Int.mul_assoc,Int.one_mul,sub,add,scale,delta,t,Int.sub_zero]
theorem exactResponse (h : f.Full g) (P : V → W → Int) (x : Vec V)
    (l : annihilates f.v f.cols x) :
    response f.v (f.residuals g P) x=900*norm f.v x+16*(S f.v.ls x*S f.v.ls x) := by
  have z := f.identity g h x (fun _ => 0)
  have nul : ∀ M : V → W → Int, ∀ i, mv f.w.ls M (fun _ => 0) i=0 := by
    intro M i;simp [mv,constant]
  simp only [value,offset,nul,Int.sub_zero,f.qker x l,Int.mul_add,
    Int.mul_left_comm (x _) 56,add,scale,right] at z
  have r : ∀ a b : Int, (2*a+b)*(2*a+b)=4*(a*a+a*b)+b*b := by
    intro a b;simp only [Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_left_comm a 2,Int.mul_left_comm b 2]
    rw [Int.mul_comm b a];omega
  have d : ∀ t : Int, (2*t)*(2*t)=4*(t*t) := by intro t;rw [Int.mul_assoc,Int.mul_left_comm t 2,← Int.mul_assoc];rfl
  simp only [response,residuals,mapS,f.observed g x l,d,r,add,scale]
  unfold norm dot
  omega
theorem barrier (h : f.Full g) (P : V → W → Int) :
    900*(2352-(f.w.ls.length:Int))≤energy f.v (f.residuals g P) := by
  have z : Lower f.v (f.residuals g P) f.cols 900 := by
    intro x l;rw [f.exactResponse g h P x l];have := square (S f.v.ls x);omega
  have t := codim f.v (by decide : (0:Int)≤900) z
  simpa only [cols,List.length_map,f.size] using t
theorem impossible (h : f.Full g) (P : V → W → Int) (m : f.w.ls.length≤898) :
    1308600≤energy f.v (f.residuals g P) ∧ ¬ energy f.v (f.residuals g P)<321600 := by
  have := f.barrier g h P;omega
def lossSum (Z : V → V → Int) :=
  S f.v.ls (fun j => S f.v.ls (fun i => (2*g.A i j-Z j i)*(2*g.A i j-Z j i)))
theorem bridge (P : V → W → Int) (Z : V → V → Int)
    (z : ∀ j i, 2*Z j i+2*eqI j i=mv f.w.ls f.U (P j) i) :
    energy f.v (f.residuals g P)=4*f.lossSum g Z := by
  have r : ∀ j i, f.residualCol g P j i=2*(2*g.A i j-Z j i) := by
    intro j i;unfold residualCol;rw [← z,g.sym j i];omega
  have d : ∀ t : Int, (2*t)*(2*t)=4*(t*t) := by
    intro t;rw [Int.mul_assoc,Int.mul_left_comm t 2,← Int.mul_assoc];rfl
  simp only [energy,residuals,mapS,norm,dot,r,d,scale,lossSum]
theorem noColumnRoute (h : f.Full g) (P : V → W → Int) (Z : V → V → Int)
    (z : ∀ j i, 2*Z j i+2*eqI j i=mv f.w.ls f.U (P j) i) (m : f.w.ls.length≤898) :
    327150≤f.lossSum g Z ∧ ¬f.lossSum g Z<80400 := by
  have t := f.impossible g h P m;rw [f.bridge g P Z z] at t;omega
#print axioms exactResponse
#print axioms barrier
#print axioms noColumnRoute
end Frame
end
end Residue
