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
theorem diagH (j : V) : f.H j j=17 := by
  have s : (fun x => f.U j x*f.U j x)=f.U j := by
    funext x;rcases f.ub j x with e|e <;> simp [e]
  unfold H;rw [s,f.width]
def thin := ∀ j k, j≠k → f.H j k≤1
theorem thinOf (p : f.Pack g) : f.thin := by
  intro j k n
  have z := p.1 j k;unfold slack at z;rw [show eqI j k=0 from if_neg n] at z
  have := nn f.v.ls (fun i => g.A j i*g.A k i) (by
    intro i _;rcases g.bitA j i with a|a <;> rcases g.bitA k i with b|b <;> simp [a,b])
  have := g.bitA j k;omega
def score (i j : V) := S f.w.ls (fun x => f.U j x*f.miss g i x)
def Ext (h : Graph V) := f.Full h ∧ ∀ i j, g.A i j ≤ h.A i j
variable {g} {h : Graph V}
def inc (g h : Graph V) (i j : V) := h.A i j-g.A i j
theorem incBit (e : f.Ext g h) (i j : V) : inc g h i j=0 ∨ inc g h i j=1 := by
  have := e.2 i j;have := h.bitA i j;have := g.bitA i j;unfold inc;omega
theorem incMass (e : f.Ext g h) (i : V) :
    S f.v.ls (inc g h i)=f.deficit g i := by
  unfold inc deficit;rw [sub];change f.d h i - f.d g i = _
  rw [e.1.2.2]
theorem expand (e : f.Ext g h) (i : V) (x : W) :
    f.miss g i x=S f.v.ls (fun k => inc g h i k*f.U k x) := by
  unfold miss;rw [← e.1.2.1 i x]
  simp only [mixed,inc,Int.sub_mul,sub]
theorem contraction (e : f.Ext g h) (i j : V) :
    f.score g i j=S f.v.ls (fun k => inc g h i k*f.H j k) := by
  unfold score
  simp only [f.expand e,← scale]
  rw [swap]
  have s : ∀ k x, f.U j x*(inc g h i k*f.U k x)=inc g h i k*(f.U j x*f.U k x) :=
    fun _ _ => Int.mul_left_comm _ _ _
  simp only [s,scale,H]
theorem partialPack (e : f.Ext g h) : f.Pack g :=
  f.hereditary h g ((f.criterion h).mp e.1).1 e.2
theorem upper (e : f.Ext g h) (i j : V) : f.score g i j≤17 := by
  have p := f.partialPack e
  have q := mono f.w.ls (fun x => f.U j x*f.miss g i x) (f.U j) (by
    intro x _
    have z := nn f.v.ls (fun k => g.A i k*f.U k x) (by
      intro k _;rcases g.bitA i k with a|a <;> rcases f.ub k x with b|b <;> simp [a,b])
    have := f.tb i x
    dsimp only [miss,mixed];rcases f.ub j x with a|a <;> rw [a] <;> omega)
  rw [f.width] at q;exact q
theorem hit (e : f.Ext g h) (i j : V) (a : inc g h i j=1) : f.score g i j=17 := by
  have z := term f.v.ls (fun k => inc g h i k*f.H j k) (by
    intro k _
    have u : 0≤f.H j k := nn _ _ (by
      intro x _;rcases f.ub j x with s|s <;> rcases f.ub k x with b|b <;> simp [s,b])
    dsimp only;rcases f.incBit e i k with l|l <;> rw [l] <;> omega) j (f.v.all j)
  dsimp only at z;rw [a,f.diagH,← f.contraction e] at z
  have := f.upper e i j;omega
theorem missBound (e : f.Ext g h) (i j : V) (a : inc g h i j=0) :
    f.score g i j≤f.deficit g i := by
  rw [f.contraction e,← f.incMass e]
  apply mono;intro k _
  by_cases n : j=k
  · subst k;simp [a]
  have := f.thinOf g (f.partialPack e) j k n
  rcases f.incBit e i k with l|l <;> simp [l,this]
def forced (g : Graph V) (i j : V) := f.deficit g i<17 ∧ f.score g i j=17
theorem readout (e : f.Ext g h) (i j : V) (l : f.deficit g i<17) :
    inc g h i j=1 ↔ f.forced g i j := by
  constructor
  · exact fun a => ⟨l,f.hit e i j a⟩
  · rintro ⟨_,q⟩
    rcases f.incBit e i j with a|a
    · have := f.missBound e i j a;omega
    · exact a
def option (g : Graph V) (i j : V) :=
  f.score g i j=17 ∧ f.score g j i=17 ∧ g.A i j=0 ∧ i≠j
def closed (g : Graph V) := ∀ i j, f.option g i j → f.deficit g i<17 ∨ f.deficit g j<17
theorem available (e : f.Ext g h) (i j : V) (a : inc g h i j=1) : f.option g i j := by
  have b : inc g h j i=1 := by unfold inc;rw [g.sym j i,h.sym j i];exact a
  refine ⟨f.hit e i j a,f.hit e j i b,?_,?_⟩
  · unfold inc at a;have := h.bitA i j;have := g.bitA i j;omega
  · intro n;subst j;unfold inc at a;rw [g.diag,h.diag] at a;omega
def prediction (g : Graph V) (i j : V) :=
  g.A i j=1 ∨ f.forced g i j ∨ f.forced g j i
theorem decode (e : f.Ext g h) (c : f.closed g) (i j : V) :
    h.A i j=1 ↔ f.prediction g i j := by
  constructor
  · intro r;by_cases a : g.A i j=1
    · exact Or.inl a
    have z : inc g h i j=1 := by unfold inc;have := g.bitA i j;omega
    have w := f.available e i j z
    rcases c i j w with u|u
    · exact Or.inr (Or.inl ⟨u,w.1⟩)
    · exact Or.inr (Or.inr ⟨u,w.2.1⟩)
  · rintro (a|a|a)
    · have := e.2 i j;have := h.bitA i j;omega
    · have z := (f.readout e i j a.1).mpr a;unfold inc at z;have := h.bitA i j;have := g.bitA i j;omega
    · have z := (f.readout e j i a.1).mpr a;unfold inc at z;rw [g.sym j i,h.sym j i] at z
      have := h.bitA i j;have := g.bitA i j;omega
theorem test (c : f.closed g) (a : ∀ i j, h.A i j=1 ↔ f.prediction g i j) :
    (∃ b, f.Ext g b) ↔ f.Pack h ∧ 94080≤f.mass h := by
  rw [← f.criterion]
  constructor
  · rintro ⟨b,e⟩
    have eq : b.A=h.A := by
      funext i j
      have := (f.decode e c i j).trans (a i j).symm
      have := b.bitA i j;have := h.bitA i j;omega
    have r : b=h := by cases b;cases h;congr
    rw [← r];exact e.1
  · intro p;refine ⟨h,p,fun i j => ?_⟩
    rcases g.bitA i j with z|z
    · have := h.bitA i j;omega
    · rw [(a i j).mpr (Or.inl z),z];omega
theorem unique (c : f.closed g) (e : f.Ext g h) {b : Graph V} (q : f.Ext g b) :
    h.A=b.A := by
  funext i j
  have := (f.decode e c i j).trans (f.decode q c i j).symm
  have := b.bitA i j;have := h.bitA i j;omega
abbrev Mask (V : Type) := V → V → Prop
def toll (s : Mask V) (i j k : V) (v : W → Int) : Int :=
  if s i k ∧ j≠k then (S f.w.ls (fun x => f.U k x*v x)).natAbs else 0
def price (v : W → Int) (j : V) := S f.w.ls (fun x => f.U j x*v x)
def pivot (s : Mask V) (i j : V) :=
  ∃ v, S f.v.ls (fun k => f.toll s i j k v)<f.price v j
def covers (s : Mask V) (a b : Graph V) := ∀ i j, a.A i j≠b.A i j → s i j
variable {a b : Graph V}
theorem evaluate (e : f.Full a) (v : W → Int) (i : V) :
    S f.v.ls (fun k => a.A i k*f.price v k)=S f.w.ls (fun x => f.T i x*v x) := by
  unfold price;simp only [← scale,Int.mul_assoc]
  rw [swap];simp only [← Int.mul_assoc,right]
  have t : ∀ x, S f.v.ls (fun k => a.A i k*f.U k x)=f.T i x := e.2.1 i
  simp only [t]
theorem symmetricBound (s : Mask V) (c : covers s a b) (i j : V)
    (d : a.A i j=1) (r : b.A i j=0) (v : W → Int) :
    f.price v j ≤ S f.v.ls (fun k => f.toll s i j k v)+
      S f.v.ls (fun k => a.A i k*f.price v k)-S f.v.ls (fun k => b.A i k*f.price v k) := by
  have z := mono f.v.ls (fun k => eqI j k*f.price v k)
    (fun k => f.toll s i j k v+a.A i k*f.price v k-b.A i k*f.price v k) (by
      intro k _
      dsimp only
      by_cases l : j=k
      · subst k;simp [eqI,toll,d,r]
      rw [show eqI j k=0 from if_neg l]
      change 0*_ ≤ (if s i k ∧ j≠k then ((f.price v k).natAbs:Int) else 0)+_-_
      by_cases e : a.A i k=b.A i k
      · rw [e];split <;> omega
      rw [if_pos ⟨c i k e,l⟩]
      have p := @Int.le_natAbs (f.price v k)
      have y := @Int.le_natAbs (-f.price v k)
      rw [Int.natAbs_neg] at y
      rcases a.bitA i k with t|t <;> rcases b.bitA i k with u|u <;> rw [t,u] <;> omega)
  rw [delta,sub,add] at z;exact z
theorem eliminate (h : f.Full a) (q : f.Full b) {s : Mask V} (c : covers s a b)
    (i j : V) (p : f.pivot s i j) : a.A i j=b.A i j := by
  obtain ⟨v,p⟩ := p
  have rev : covers s b a := fun x y d => c x y (Ne.symm d)
  by_cases l : a.A i j=b.A i j
  · exact l
  rcases a.bitA i j with t|t <;> rcases b.bitA i j with u|u
  · omega
  · have z := f.symmetricBound s rev i j u t v
    rw [f.evaluate q,f.evaluate h] at z;omega
  · have z := f.symmetricBound s c i j t u v
    rw [f.evaluate h,f.evaluate q] at z;omega
  · omega
def initial (i j : V) := i≠j ∧ f.eligible i j ∧ f.eligible j i
def refineMask (s : Mask V) (i j : V) :=
  s i j ∧ ¬ f.pivot s i j ∧ ¬ f.pivot s j i
def stage (s : Mask V) : Nat → Mask V
  | 0 => s
  | n+1 => f.refineMask (stage s n)
theorem start (h : f.Full a) (q : f.Full b) : covers f.initial a b := by
  intro i j d
  have l : i≠j := by intro t;subst j;rw [a.diag,b.diag] at d;omega
  by_cases r : a.A i j=1
  · exact ⟨l,f.eligibleOf a h.2.1 i j r,f.eligibleOf a h.2.1 j i (by rw [a.sym];exact r)⟩
  have t : b.A i j=1 := by have := a.bitA i j;have := b.bitA i j;omega
  exact ⟨l,f.eligibleOf b q.2.1 i j t,f.eligibleOf b q.2.1 j i (by rw [b.sym];exact t)⟩
theorem invariant (h : f.Full a) (q : f.Full b) {s : Mask V} (c : covers s a b) (n : Nat) :
    covers (f.stage s n) a b := by
  induction n with
  | zero => exact c
  | succ n ih =>
    intro i j d
    refine ⟨ih i j d,fun p => d (f.eliminate h q ih i j p),fun p => d ?_⟩
    rw [a.sym,b.sym];exact f.eliminate h q ih j i p
theorem complete (h : f.Full a) (q : f.Full b) (n : Nat)
    (empty : ∀ i j, ¬ f.stage f.initial n i j) : a.A=b.A := by
  funext i j;exact Classical.byContradiction (fun d => empty i j (f.invariant h q (f.start h q) n i j d))
def overlap (s : Mask V) (i j k : V) := if s i k ∧ j≠k then f.H k j else 0
theorem hn (i j : V) : 0≤f.H i j := nn _ _ (by
  intro x _;rcases f.ub i x with a|a <;> rcases f.ub j x with b|b <;> simp [a,b])
theorem sparse (s : Mask V) (i j : V) (l : S f.v.ls (f.overlap s i j)<17) :
    f.pivot s i j := by
  refine ⟨f.U j,?_⟩
  have a : (fun k => f.toll s i j k (f.U j))=f.overlap s i j := by
    funext k;unfold toll overlap
    split
    · exact Int.natAbs_of_nonneg (f.hn k j)
    · rfl
  rw [a];change _ < f.H j j;rw [f.diagH];exact l
def others (s : Mask V) (i j k : V) : Int := if s i k ∧ j≠k then 1 else 0
def contrast (j : V) (x : W) := 34*f.U j x-1
theorem contrastValue (j k : V) : f.price (f.contrast j) k=34*f.H k j-17 := by
  simp only [price,contrast,Int.mul_sub,Int.mul_one,Int.mul_left_comm (f.U k _) 34,sub,scale,f.width,H]
theorem small (t : f.thin) (s : Mask V) (i j : V)
    (l : S f.v.ls (others s i j)≤32) : f.pivot s i j := by
  refine ⟨f.contrast j,?_⟩
  have z := mono f.v.ls (fun k => f.toll s i j k (f.contrast j))
    (fun k => 17*others s i j k) (by
      intro k _
      dsimp only [others,toll];split
      · next h =>
          change ((f.price (f.contrast j) k).natAbs:Int)≤17*1
          rw [f.contrastValue]
          have := f.hn k j;have := t k j (Ne.symm h.2)
          rcases (show f.H k j=0 ∨ f.H k j=1 by omega) with e|e <;> rw [e] <;> decide
      · omega)
  rw [scale] at z;rw [f.contrastValue,f.diagH];omega
theorem survivor (h : f.Full a) (q : f.Full b) {s : Mask V} (c : covers s a b)
    (i j : V) (d : a.A i j≠b.A i j) :
    33≤S f.v.ls (others s i j) ∧ 17≤S f.v.ls (f.overlap s i j) := by
  have no : ¬f.pivot s i j := fun p => d (f.eliminate h q c i j p)
  have t := f.thinOf a ((f.criterion a).mp h).1
  exact ⟨by apply Int.le_of_not_gt;intro l;exact no (f.small t s i j (by omega)),
    Int.le_of_not_gt (fun l => no (f.sparse s i j l))⟩
#print axioms eliminate
#print axioms invariant
#print axioms complete
#print axioms survivor
end Frame
end
end Residue
