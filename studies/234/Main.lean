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

structure Boundary (V W : Type) where
  lines : Universe V
  points : Universe W
  C : V → W → Int
  binary : ∀ i w, C i w=0 ∨ C i w=1
namespace Boundary
variable (p : Boundary V W)
abbrev Matrix (V : Type) := V → V → Int
structure Full (A : Matrix V) : Prop where
  bitA : ∀ i j, A i j=0 ∨ A i j=1
  sym : ∀ i j, A i j=A j i
  zero : ∀ i, A i i=0
  regular : ∀ i, S p.lines.ls (A i)=49
  spread : ∀ i w, p.C i w+S p.lines.ls (fun j => A i j*p.C j w)=1
  path : ∀ i j, S p.lines.ls (fun k => A i k*A j k)+A i j+
    S p.points.ls (fun w => p.C i w*p.C j w)=56*eqI i j+1
end Boundary
namespace Grid
open Boundary
variable {V W : Type} {p : Boundary V W} {A : Matrix V}
def meet (p : Boundary V W) (i j : V) := S p.points.ls (fun w => p.C i w*p.C j w)
theorem meetSym (i j : V) : meet p i j=meet p j i := by
  unfold meet;congr 1;funext w;rw [Int.mul_comm]
theorem meetPos (i j : V) : 0≤meet p i j := by
  apply nn;intro w _;rcases p.binary i w with a|a <;> rcases p.binary j w with b|b <;> simp [a,b]
variable (h : p.Full A)
include h
theorem onDiag (i : V) : meet p i i=8 := by
  have w := h.path i i;rw [show eqI i i=1 from if_pos rfl,h.zero] at w
  have e : (fun k => A i k*A i k)=A i := by
    funext k;rcases h.bitA i k with a|a <;> simp [a]
  rw [e,h.regular] at w;unfold meet;omega
theorem weight8 (i : V) : S p.points.ls (p.C i)=8 := by
  have e : (fun w => p.C i w*p.C i w)=p.C i := by
    funext w;rcases p.binary i w with a|a <;> simp [a]
  have r := onDiag h i;unfold meet at r;rwa [e] at r
theorem small (i j : V) (n : i≠j) : meet p i j≤1 := by
  have w := h.path i j;rw [show eqI i j=0 from if_neg n] at w
  have z := nn p.lines.ls (fun k => A i k*A j k) (by
    intro k _;rcases h.bitA i k with a|a <;> rcases h.bitA j k with b|b <;> simp [a,b])
  have := h.bitA i j;unfold meet;omega
theorem rowQ (i j : V) :
    S p.lines.ls (fun v => A i v*meet p j v)=8-meet p j i := by
  unfold meet;simp only [← scale];rw [swap]
  have e : ∀ w, S p.lines.ls (fun v => A i v*(p.C j w*p.C v w))=
      p.C j w-p.C j w*p.C i w := by
    intro w;simp only [Int.mul_left_comm (A i _) (p.C j w),scale]
    have a := h.spread i w
    rcases p.binary j w with t|t <;> rw [t] <;> omega
  simp only [e,sub,weight8 h]
local notation "K" => meet p
local notation "L" => p.lines.ls
theorem column57 (n : p.lines.ls.length=2850) (w : W) :
    S L (fun i => p.C i w)=57 := by
  have e : ∀ i, p.C i w+S L (fun j => A i j*p.C j w)=1 := fun i => h.spread i w
  have t := congrArg (S L) (funext e)
  rw [add,swap,constant,n] at t
  have z : ∀ j, S L (fun i => A i j*p.C j w)=49*p.C j w := by
    intro j;simp only [h.sym _ j,right,h.regular]
  simp only [z,scale] at t;omega
theorem totalK (n : p.lines.ls.length=2850) (i : V) : S L (K i)=456 := by
  unfold meet;rw [swap];simp only [scale,column57 h n,right,weight8 h];decide
theorem skewEdge (i j : V) (a : A i j=1) : K i j=0 := by
  have d : i≠j := by intro e;subst j;rw [h.zero] at a;contradiction
  have b := h.path i j
  change _+_+K i j=_ at b
  rw [show eqI i j=0 from if_neg d,a] at b
  have := meetPos (p:=p) i j
  have := nn L (fun k => A i k*A j k) (by
    intro k _;rcases h.bitA i k with t|t <;> rcases h.bitA j k with r|r <;> simp [t,r])
  omega
def applyA (p : Boundary V W) (A : Matrix V) (f : V → Int) (i : V) :=
  S p.lines.ls (fun j => A i j*f j)
theorem application (f : V → Int) (i : V) :
    S L (fun j => K i j*f j)=56*f i + S L f - applyA p A f i -
      applyA p A (applyA p A f) i := by
  have y : ∀ j, K i j=56*eqI i j+1-A i j-prod p.lines A A i j := by
    intro j;have q := h.path i j;unfold prod meet
    simp only [h.sym _ j];rw [h.sym j i];omega
  have r : S L (fun j => prod p.lines A A i j*f j)=applyA p A (applyA p A f) i := by
    unfold prod applyA;simp only [← right,← scale,Int.mul_assoc];rw [swap]
  simp only [y,Int.sub_mul,Int.add_mul,Int.one_mul,Int.mul_assoc,sub,add,scale,delta,r];rfl
theorem pencil (n : p.lines.ls.length=2850) (i : V) (w : W) :
    S L (fun j => K i j*p.C j w)=56*p.C i w+8 := by
  have a : applyA p A (fun j => p.C j w)=(fun j => 1-p.C j w) := by
    funext j;unfold applyA;dsimp only;have := h.spread j w;omega
  rw [application h (fun j => p.C j w),column57 h n,a]
  unfold applyA;simp only [Int.mul_sub,Int.mul_one,sub,h.regular]
  have := h.spread i w;omega
theorem gram (n : p.lines.ls.length=2850) (i j : V) :
    S L (fun v => K i v*K j v)=56*K i j+64 := by
  have a : applyA p A (K j)=(fun v => 8-K j v) := funext (fun v => rowQ h v j)
  rw [application h (K j),totalK h n,a]
  unfold applyA;simp only [Int.mul_sub,sub,right,h.regular,rowQ h,meetSym j i];omega
def tangent (p : Boundary V W) (u i : V) := meet p u i-8*eqI u i
def skew (p : Boundary V W) (u i : V) := 1-tangent p u i-eqI u i
def grid (p : Boundary V W) (u v i : V) := meet p u i*meet p v i
def edge (p : Boundary V W) (A : Matrix V) (u i j : V) :=
  meet p u i*(A i j*meet p u j)
def score (p : Boundary V W) (A : Matrix V) (u v : V) :=
  S p.lines.ls (fun i => S p.lines.ls (fun j => edge p A u i j*grid p i j v))
def residual (p : Boundary V W) (A : Matrix V) (u v : V) :=
  score p A u v-64-34*meet p u v-2800*eqI u v
theorem casesK (u v : V) : (u=v ∧ K u v=8) ∨ (u≠v ∧ (K u v=0 ∨ K u v=1)) := by
  by_cases a : u=v
  · subst v;exact .inl ⟨rfl,onDiag h u⟩
  have := small h u v a;have := meetPos (p:=p) u v;right;exact ⟨a,by omega⟩
theorem filterK (u i : V) : skew p u i=if K u i=0 then 1 else 0 := by
  unfold skew tangent eqI
  rcases casesK h u i with ⟨a,b⟩|⟨a,b|b⟩ <;> simp [b,eqI,a,onDiag h] <;> omega
theorem gridBit (u v : V) (d : K u v=0) (i : V) :
    grid p u v i=0 ∨ grid p u v i=1 := by
  unfold grid
  rcases casesK h u i with ⟨a,_⟩|⟨_,b⟩
  · subst i;rw [meetSym v u,d];simp
  rcases casesK h v i with ⟨a,_⟩|⟨_,e⟩
  · subst i;simp [d]
  rcases b with b|b <;> rcases e with e|e <;> simp [b,e]
theorem grid64 (n : p.lines.ls.length=2850) (u v : V) (d : K u v=0) :
    S L (grid p u v)=64 := by
  unfold grid;rw [gram h n,d];decide
theorem sizes (n : p.lines.ls.length=2850) (u : V) :
    S L (tangent p u)=448 ∧ S L (skew p u)=2401 := by
  unfold skew tangent;simp only [sub,scale,constant,deltaOne,totalK h n,n];decide
theorem rowEdge (u i : V) : S L (edge p A u i)=7*tangent p u i := by
  unfold edge tangent;rw [scale,rowQ h]
  rcases casesK h u i with ⟨a,b⟩|⟨a,b|b⟩ <;> rw [b] <;> simp [eqI,a]
theorem edgeSum (n : p.lines.ls.length=2850) (u : V) :
    S L (fun i => S L (edge p A u i))=3136 := by
  simp only [rowEdge h,scale,(sizes h n u).1];decide
theorem edgeSym (u i j : V) : edge p A u i j=edge p A u j i := by
  unfold edge;rw [h.sym i j];ac_rfl
theorem onEdge (u i j : V) (r : edge p A u i j≠0) :
    A i j=1 ∧ K i j=0 ∧ K u i=1 ∧ K u j=1 := by
  unfold edge at r
  have a := (h.bitA i j).resolve_left (by intro t;simp [t] at r)
  have d := skewEdge h i j a
  have e : u≠i := by intro t;subst u;simp [d] at r
  have f : u≠j := by intro t;subst u;simp [meetSym j i,d] at r
  have b := small h u i e;have c := small h u j f
  have := meetPos (p:=p) u i;have := meetPos (p:=p) u j
  have l : K u i≠0 := by intro t;simp [t] at r
  have k : K u j≠0 := by intro t;simp [t] at r
  omega
omit h in
theorem internal (u v : V) :
    score p A u v=S L (fun i => S L (fun j => grid p u v i*(A i j*grid p u v j))) := by
  unfold score edge grid;congr 1;funext i;congr 1;funext j
  rw [meetSym i v,meetSym j v];ac_rfl
omit h in
theorem scoreSym (u v : V) : score p A u v=score p A v u := by
  rw [internal,internal v u]
  have t : grid p u v=grid p v u := by funext k;unfold grid;rw [Int.mul_comm]
  rw [t]
theorem scoreSum (n : p.lines.ls.length=2850) (u : V) :
    S L (score p A u)=200704 := by
  have e : ∀ i j, S L (fun v => edge p A u i j*grid p i j v)=edge p A u i j*64 := by
    intro i j;rw [scale];by_cases a : edge p A u i j=0
    · simp [a]
    rw [grid64 h n i j (onEdge h u i j a).2.1]
  unfold score;rw [swap]
  have t : ∀ i, S L (fun v => S L (fun j => edge p A u i j*grid p i j v))=
      S L (edge p A u i)*64 := by intro i;rw [swap];simp only [e,right]
  simp only [t,right,edgeSum h n];decide
theorem centered (n : p.lines.ls.length=2850) (u : V) :
    S L (residual p A u)=0 := by
  unfold residual;rw [sub,sub,sub,scoreSum h n,constant,n,scale,totalK h n,scale,deltaOne];decide
theorem selfScore (n : p.lines.ls.length=2850) (u : V) : score p A u u=3136 := by
  have r : ∀ i j, edge p A u i j*grid p i j u=edge p A u i j := by
    intro i j;by_cases a : edge p A u i j=0
    · simp [a]
    obtain ⟨_,_,d,e⟩ := onEdge h u i j a
    unfold grid;rw [meetSym i u,meetSym j u,d,e];simp
  unfold score;simp only [r,edgeSum h n]
theorem selfZero (n : p.lines.ls.length=2850) (u : V) : residual p A u u=0 := by
  unfold residual;rw [selfScore h n,onDiag h,show eqI u u=1 from if_pos rfl];decide
omit h in
theorem incidence (i : V) (w : W) (x : p.C i w=1) (j : V) (y : p.C j w=1) :
    1≤K i j := by
  have r := term p.points.ls (fun t => p.C i t*p.C j t) (by
    intro t _;rcases p.binary i t with a|a <;> rcases p.binary j t with b|b <;> simp [a,b])
    w (p.points.all _)
  dsimp only at r;rw [x,y] at r;exact r
omit h in
theorem common (i j : V) (x : K i j=1) : ∃ w, p.C i w=1 ∧ p.C j w=1 := by
  obtain ⟨w,r⟩ := pick p.points (fun w => p.C i w*p.C j w) (by
    intro w;rcases p.binary i w with a|a <;> rcases p.binary j w with b|b <;> simp [a,b])
    (by change 0<K i j;omega)
  exact ⟨w,by rcases p.binary i w with a|a <;> simp_all only [a,Int.zero_mul,Int.one_mul,Int.zero_ne_one,true_and]⟩
theorem adjacentOff (i j : V) (a : A i j=1) (w : W) (x : p.C i w=1) :
    p.C j w=0 := by
  rcases p.binary j w with r|r
  · exact r
  have := incidence i w x j r;have := skewEdge h i j a;omega
theorem touch (i : V) (w : W) (x : p.C i w=1) (j : V) (y : p.C j w=1) :
    K i j=1+7*eqI i j := by
  by_cases d : i=j
  · subst j;simp [onDiag h,eqI]
  rw [show eqI i j=0 from if_neg d];have := incidence i w x j y;have := small h i j d;omega
def Flat (p : Boundary V W) : Prop :=
  ∀ (u v : V) (w : W), meet p u v=1 → p.C u w=1 → p.C v w=1 →
    ∀ i j, p.C i w=0 → p.C j w=0 →
    grid p u v i=1 → grid p u v j=1 → 1≤meet p i j
def piece (p : Boundary V W) (A : Matrix V) (u v i j : V) :=
  grid p u v i*(A i j*grid p u v j)
def leak (p : Boundary V W) (A : Matrix V) (u v : V) (w : W) (i j : V) :=
  piece p A u v i j*(1-p.C i w-p.C j w)
theorem pieceSwap (u v i j : V) : piece p A u v i j=piece p A u v j i := by
  unfold piece;rw [h.sym i j];ac_rfl
theorem pieceData (u v i j : V) (r : piece p A u v i j≠0) :
    A i j=1 ∧ K i j=0 ∧ grid p u v i=1 ∧ grid p u v j=1 := by
  have s : edge p A u i j≠0 ∧ edge p A v i j≠0 := by
    have k : piece p A u v i j=edge p A u i j*(K v i*K v j) := by
      unfold piece edge grid;ac_rfl
    have l : piece p A u v i j=edge p A v i j*(K u i*K u j) := by
      unfold piece edge grid;ac_rfl
    constructor
    · intro a;rw [k,a,Int.zero_mul] at r;contradiction
    · intro a;rw [l,a,Int.zero_mul] at r;contradiction
  obtain ⟨a,b,c,d⟩ := onEdge h u i j s.1
  obtain ⟨_,_,e,f⟩ := onEdge h v i j s.2
  exact ⟨a,b,by unfold grid;rw [c,e];decide,by unfold grid;rw [d,f];decide⟩
theorem leakBit (u v : V) (w : W) (i j : V) :
    leak p A u v w i j=0 ∨
    (leak p A u v w i j=1 ∧ p.C i w=0 ∧ p.C j w=0 ∧ piece p A u v i j≠0) := by
  by_cases r : piece p A u v i j=0
  · left;simp [leak,r]
  obtain ⟨a,b,c,d⟩ := pieceData h u v i j r
  have t : piece p A u v i j=1 := by unfold piece;rw [a,c,d];decide
  unfold leak;rw [t]
  rcases p.binary i w with x|x
  · rcases p.binary j w with y|y <;> simp [x,y,r]
  · simp [x,adjacentOff h i j a w x]
theorem discharge (u v : V) (w : W) (x : p.C u w=1) (y : p.C v w=1) (i j : V) :
    piece p A u v i j*p.C i w=grid p u v j*(A j i*p.C i w) := by
  rcases p.binary i w with b|b
  · simp [b]
  rw [b,h.sym j i];unfold piece
  by_cases t : i=u
  · subst i;rcases h.bitA u j with a|a
    · simp [a]
    simp [grid,skewEdge h _ _ a]
  by_cases l : i=v
  · subst i;rcases h.bitA v j with a|a
    · simp [a]
    simp [grid,skewEdge h _ _ a]
  have k : grid p u v i=1 := by
    unfold grid;rw [touch h u w x i b,touch h v w y i b];simp [eqI,Ne.symm t,Ne.symm l]
  simp [k,Int.mul_comm]
theorem pencilProduct (n : p.lines.ls.length=2850) (u v : V) (w : W)
    (x : p.C u w=1) (y : p.C v w=1) (d : K u v=1) :
    S L (fun j => grid p u v j*p.C j w)=71 := by
  have e : ∀ j, grid p u v j*p.C j w=p.C j w+7*eqI u j+7*eqI v j := by
    intro j
    have k : u≠v := by intro a;subst v;rw [onDiag h] at d;contradiction
    by_cases a : u=j
    · subst j;unfold grid;rw [meetSym v u,onDiag h,d,x];simp [eqI,Ne.symm k]
    by_cases b : v=j
    · subst j;unfold grid;rw [onDiag h,d,y];simp [eqI,k]
    rcases p.binary j w with c|c
    · simp [c,eqI,a,b]
    unfold grid;rw [touch h u w x j c,touch h v w y j c];simp [eqI,a,b,c]
  simp only [e,add,column57 h n,scale,deltaOne];decide
theorem halfCross (n : p.lines.ls.length=2850) (u v : V) (w : W)
    (x : p.C u w=1) (y : p.C v w=1) (d : K u v=1) :
    S L (fun i => S L (fun j => piece p A u v i j*p.C i w))=49 := by
  have a : ∀ j, S L (fun i => A j i*p.C i w)=1-p.C j w := by
    intro j;have := h.spread j w;omega
  rw [swap];simp only [discharge h u v w x y,scale,a,Int.mul_sub,Int.mul_one,sub]
  rw [pencilProduct h n u v w x y d]
  have k : S L (grid p u v)=120 := by unfold grid;rw [gram h n,d];decide
  omega
theorem splitCross (n : p.lines.ls.length=2850) (u v : V) (w : W)
    (x : p.C u w=1) (y : p.C v w=1) (d : K u v=1) :
    residual p A u v=S L (fun i => S L (leak p A u v w i)) := by
  have b : S L (fun i => S L (fun j => piece p A u v i j*p.C j w))=49 := by
    rw [swap]
    have t : ∀ j, (fun i => piece p A u v i j*p.C j w)=(fun i => piece p A u v j i*p.C j w) := by
      intro j;funext i;rw [pieceSwap h u v i j]
    simp only [t];exact halfCross h n u v w x y d
  have a := halfCross h n u v w x y d
  have e : u≠v := by intro t;subst v;rw [onDiag h] at d;contradiction
  have r : score p A u v=S L (fun i => S L (piece p A u v i)) := internal _ _
  unfold leak residual;rw [d,r,show eqI u v=0 from if_neg e]
  simp only [Int.mul_sub,Int.mul_one,sub];omega
theorem nonnegative (n : p.lines.ls.length=2850) (u v : V) (d : K u v=1) :
    0≤residual p A u v := by
  obtain ⟨w,x,y⟩ := common _ _ d
  rw [splitCross h n u v w x y d]
  apply nn;intro i _;apply nn;intro j _;have := leakBit h u v w i j;omega
theorem cleanFlat (n : p.lines.ls.length=2850) (f : Flat p) (u v : V) (d : K u v=1) :
    residual p A u v=0 := by
  obtain ⟨w,x,y⟩ := common _ _ d
  rw [splitCross h n u v w x y d]
  have z : ∀ i j, leak p A u v w i j=0 := by
    intro i j;rcases leakBit h u v w i j with a|⟨_,b,c,e⟩
    · exact a
    obtain ⟨_,r,s,t⟩ := pieceData h u v i j e
    have := f u v w d x y i j b c s t;omega
  simp only [show ∀ i, leak p A u v w i=(fun _ => 0) from fun i => funext (z i),constant,Int.mul_zero]
def loss (p : Boundary V W) (A : Matrix V) (u : V) :=
  S p.lines.ls (fun v => meet p u v*residual p A u v)
def family (p : Boundary V W) (A : Matrix V) (u : V) :=
  S p.lines.ls (fun v => skew p u v*score p A u v)
theorem lossTerm (n : p.lines.ls.length=2850) (u v : V) :
    0≤K u v*residual p A u v := by
  rcases casesK h u v with ⟨a,_⟩|⟨_,a|a⟩
  · subst v;rw [selfZero h n,Int.mul_zero];omega
  · rw [a,Int.zero_mul];omega
  · rw [a,Int.one_mul];exact nonnegative h n _ _ a
theorem lossControl (n : p.lines.ls.length=2850) (u : V) :
    0≤loss p A u ∧ (loss p A u=0 ↔ ∀ v, K u v=1 → residual p A u v=0) := by
  have a : ∀ v ∈ L, 0≤K u v*residual p A u v := fun v _ => lossTerm h n u v
  refine ⟨nn L _ a,?_,?_⟩
  · intro e v d
    have t := term L _ a v (p.lines.all v)
    unfold loss at e;rw [d,Int.one_mul,e] at t
    have := nonnegative h n _ _ d;omega
  · intro r
    have t : ∀ v, K u v*residual p A u v=0 := by
      intro v;rcases casesK h u v with ⟨a,_⟩|⟨_,a|a⟩
      · subst v;rw [selfZero h n,Int.mul_zero]
      · rw [a,Int.zero_mul]
      · rw [r v a,Int.mul_zero]
    unfold loss;simp only [t,constant,Int.mul_zero]
theorem splitMass (n : p.lines.ls.length=2850) (u v : V) :
    skew p u v*score p A u v+K u v*residual p A u v=
      residual p A u v+64*skew p u v := by
  rw [filterK h]
  rcases casesK h u v with ⟨a,_⟩|⟨d,a|a⟩
  · subst v;simp [selfZero h n,onDiag h]
  · unfold residual;simp [a,eqI,d]
  · simp [a]
theorem conservation (n : p.lines.ls.length=2850) (u : V) :
    family p A u+loss p A u=153664 := by
  have r := congrArg (S L) (funext (splitMass h n u))
  rw [add,add,centered h n,scale,(sizes h n u).2] at r
  exact r
theorem mean (n : p.lines.ls.length=2850) (u : V) :
    family p A u≤64*2401 ∧
    (family p A u=64*2401 ↔ ∀ v, K u v=1 → score p A u v=98) := by
  have a := conservation h n u
  obtain ⟨b,c⟩ := lossControl h n u
  have e : ∀ v, K u v=1 → (residual p A u v=0 ↔ score p A u v=98) := by
    intro v t;have d : u≠v := by intro l;subst v;rw [onDiag h] at t;contradiction
    unfold residual;rw [t,show eqI u v=0 from if_neg d];omega
  exact ⟨by omega,fun r v d => (e v d).mp (c.mp (by omega) v d),fun r => by
    have := c.mpr (fun v d => (e v d).mpr (r v d));omega⟩
theorem projectiveMean (n : p.lines.ls.length=2850) (f : Flat p) (u : V) :
    family p A u=153664 := by
  have := conservation h n u
  have := (lossControl h n u).2.mpr (cleanFlat h n f u)
  omega
#print axioms mean
#print axioms projectiveMean
def hits (p : Boundary V W) (i j : V) (w : W) :=
  S p.lines.ls (fun v => grid p i j v*p.C v w)
def defect (p : Boundary V W) (i j : V) (w : W) :=
  hits p i j w-1-7*p.C i w-7*p.C j w
def flux (p : Boundary V W) (A : Matrix V) (u : V) (w : W) :=
  S p.lines.ls (fun v => residual p A u v*p.C v w)
def spreadCost (p : Boundary V W) (i j : V) :=
  S p.points.ls (fun w => defect p i j w*defect p i j w)
theorem sizePoints (n : p.lines.ls.length=2850) : p.points.ls.length=400 := by
  have e := swap L p.points.ls p.C
  simp only [weight8 h,column57 h n,constant,n] at e;omega
omit h in
theorem gridSwap (i j : V) : grid p i j=grid p j i := by
  funext v;unfold grid;rw [Int.mul_comm]
omit h in
theorem defectSwap (i j : V) (w : W) : defect p i j w=defect p j i w := by
  unfold defect hits;rw [gridSwap i j];omega
theorem endpoint (n : p.lines.ls.length=2850) (i j : V) (d : K i j=0)
    (w : W) (a : p.C i w=1) : defect p i j w=0 := by
  have t : p.C j w=0 := by
    rcases p.binary j w with b|b
    · exact b
    have := incidence i w a j b;omega
  have e : ∀ v, grid p i j v*p.C v w=K j v*p.C v w := by
    intro v;rcases p.binary v w with b|b
    · simp [b]
    by_cases r : i=v
    · subst v;unfold grid;simp [meetSym j i,d]
    unfold grid;rw [touch h i w a v b];simp [eqI,r]
  unfold defect hits;simp only [e,pencil h n,t,a];decide
theorem defectZero (n : p.lines.ls.length=2850) (i j : V) (d : K i j=0) :
    S p.points.ls (defect p i j)=0 := by
  have t : S p.points.ls (hits p i j)=512 := by
    unfold hits;rw [swap];simp only [scale,weight8 h,right,grid64 h n i j d];decide
  unfold defect;rw [sub,sub,sub,t,constant,sizePoints h n,scale,scale,weight8 h,weight8 h];decide
theorem defectNorm (n : p.lines.ls.length=2850) (i j : V) (d : K i j=0) :
    S p.points.ls (fun w => hits p i j w*defect p i j w)=spreadCost p i j := by
  have t : ∀ w, hits p i j w*defect p i j w=
      defect p i j w*defect p i j w+defect p i j w := by
    intro w
    rcases p.binary i w with a|a
    · rcases p.binary j w with b|b
      · have e : hits p i j w=defect p i j w+1 := by unfold defect;rw [a,b];omega
        rw [e,Int.add_mul,Int.one_mul]
      rw [defectSwap i j,endpoint h n j i (by rw [meetSym j i];exact d) w b];simp
    rw [endpoint h n i j d w a];simp
  unfold spreadCost;simp only [t,add,defectZero h n i j d,Int.add_zero]
theorem weightedEnd (n : p.lines.ls.length=2850) (u : V) (w : W) :
    S L (fun i => S L (fun j => edge p A u i j*p.C i w))=56+336*p.C u w := by
  simp only [right,rowEdge h,tangent,Int.mul_assoc,scale,Int.sub_mul,sub,pencil h n,delta]
  omega
theorem otherEnd (n : p.lines.ls.length=2850) (u : V) (w : W) :
    S L (fun i => S L (fun j => edge p A u i j*p.C j w))=56+336*p.C u w := by
  rw [swap]
  have t : ∀ j, (fun i => edge p A u i j*p.C j w)=(fun i => edge p A u j i*p.C j w) := by
    intro j;funext i;rw [edgeSym h u i j]
  simp only [t];exact weightedEnd h n u w
omit h in
theorem expandScore (u : V) (w : W) :
    S L (fun v => score p A u v*p.C v w)=
      S L (fun i => S L (fun j => edge p A u i j*hits p i j w)) := by
  unfold score;simp only [← right,Int.mul_assoc];rw [swap]
  congr 1;funext i;rw [swap];simp only [scale,hits]
theorem transfer (n : p.lines.ls.length=2850) (u : V) (w : W) :
    flux p A u w=S L (fun i => S L (fun j => edge p A u i j*defect p i j w)) := by
  have t : ∀ i j, edge p A u i j*defect p i j w=
      edge p A u i j*hits p i j w-edge p A u i j-
      7*(edge p A u i j*p.C i w)-7*(edge p A u i j*p.C j w) := by
    intro i j;unfold defect;rw [Int.mul_sub,Int.mul_sub,Int.mul_sub,Int.mul_one,
      Int.mul_left_comm _ 7,Int.mul_left_comm _ 7]
  unfold flux residual
  simp only [t,Int.sub_mul,Int.mul_assoc,sub,scale,column57 h n,pencil h n,delta]
  rw [expandScore,edgeSum h n]
  have a := weightedEnd h n u w;have b := otherEnd h n u w;omega
omit h in
theorem projectLoss (u : V) :
    loss p A u=S p.points.ls (fun w => p.C u w*flux p A u w) := by
  unfold loss flux meet;simp only [← right,← scale,Int.mul_assoc]
  rw [swap];congr 1;funext w;congr 1;funext v;rw [Int.mul_comm (p.C v w)]
omit h in
theorem dualEdge (i j : V) (w : W) :
    S L (fun u => p.C u w*(edge p A u i j*defect p i j w))=
      A i j*(hits p i j w*defect p i j w) := by
  unfold hits;rw [← right,← scale];congr 1;funext u
  unfold edge grid;rw [meetSym i u,meetSym j u];ac_rfl
theorem contracted (n : p.lines.ls.length=2850) (i j : V) :
    S p.points.ls (fun w => A i j*(hits p i j w*defect p i j w))=
      A i j*spreadCost p i j := by
  rw [scale];rcases h.bitA i j with a|a
  · simp [a]
  rw [defectNorm h n i j (skewEdge h i j a)]
theorem energy (n : p.lines.ls.length=2850) :
    S L (loss p A)=S L (fun i => S L (fun j => A i j*spreadCost p i j)) := by
  have t : ∀ w, S L (fun u => p.C u w*flux p A u w)=
      S L (fun i => S L (fun j => A i j*(hits p i j w*defect p i j w))) := by
    intro w;simp only [transfer h n,← scale];rw [swap]
    congr 1;funext i;rw [swap];simp only [dualEdge]
  have e := funext (projectLoss (p:=p) (A:=A))
  rw [e,swap];simp only [t]
  rw [swap];congr 1;funext i;rw [swap];simp only [contracted h n]
def Balanced (p : Boundary V W) (A : Matrix V) : Prop :=
  ∀ i j, A i j=1 → ∀ w, defect p i j w=0
omit h in
theorem vanish (l : Universe V) (f : V → Int) (b : ∀ i, 0≤f i)
    (a : S l.ls f=0) (i : V) : f i=0 := by
  have := term l.ls f (fun j _ => b j) i (l.all i);have := b i;omega
omit h in
theorem squarePos (x : Int) : 0≤x*x := by
  by_cases t : 0≤x
  · exact Int.mul_nonneg t t
  have r : 0≤ -x := by omega
  simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using Int.mul_nonneg r r
theorem costPos (i j : V) : 0≤A i j*spreadCost p i j := by
  exact Int.mul_nonneg (by have := h.bitA i j;omega) (nn _ _ (fun _ _ => squarePos _))
theorem rigid (n : p.lines.ls.length=2850) :
    S L (loss p A)=0 ↔ Balanced p A := by
  rw [energy h n]
  constructor
  · intro a i j b w
    have t := vanish p.lines _ (fun i => nn L _ (fun j _ => costPos h i j)) a i
    have r := vanish p.lines _ (costPos h i) t j
    rw [b,Int.one_mul] at r
    have z := vanish p.points (fun w => defect p i j w*defect p i j w)
      (fun _ => squarePos _) r w
    exact (Int.mul_eq_zero.mp z).elim id id
  · intro a
    have t : ∀ i j, A i j*spreadCost p i j=0 := by
      intro i j;rcases h.bitA i j with b|b
      · simp [b]
      unfold spreadCost;simp only [a i j b,constant,Int.mul_zero]
    simp only [t,constant,Int.mul_zero]
theorem characterization (n : p.lines.ls.length=2850) :
    (∀ u, family p A u=153664) ↔ Balanced p A := by
  rw [← rigid h n]
  constructor
  · intro a
    have t : loss p A=(fun _ => 0) := by
      funext u;have := conservation h n u;rw [a u] at this;omega
    rw [t,constant,Int.mul_zero]
  · intro a u
    have := vanish p.lines (loss p A) (fun i => (lossControl h n i).1) a u
    have := conservation h n u;omega
theorem fromFlat (n : p.lines.ls.length=2850) (f : Flat p) : Balanced p A :=
  (characterization h n).mp (projectiveMean h n f)
theorem pencilBalance (n : p.lines.ls.length=2850) (b : Balanced p A) (u : V) (w : W) :
    flux p A u w=0 := by
  rw [transfer h n]
  have a : ∀ i j, edge p A u i j*defect p i j w=0 := by
    intro i j;rcases h.bitA i j with t|t
    · simp [edge,t]
    · simp [b i j t]
  simp only [a,constant,Int.mul_zero]
#print axioms energy
#print axioms characterization
#print axioms pencilBalance
omit h in
theorem parity (R : Matrix V) (s : ∀ i j, R i j=R j i) (z : ∀ i, R i i=0)
    (l : List V) : ∃ b : Int, S l (fun i => S l (R i))=2*b := by
  induction l with
  | nil => exact ⟨0,rfl⟩
  | cons i l ih =>
    obtain ⟨b,e⟩ := ih
    refine ⟨b+S l (R i),?_⟩
    have a : ∀ j, S (i::l) (R j)=R i j+S l (R j) := by
      intro j;change R j i+S l (R j)=_;rw [s j i]
    change S (i::l) (R i)+S l (fun j => S (i::l) (R j))=_
    simp only [a,z,add,e];omega
def m (p : Boundary V W) (A : Matrix V) (u v : V) := score p A u v / 2
def dev (p : Boundary V W) (A : Matrix V) (u v : V) :=
  skew p u v*(m p A u v-32)
theorem twice (u v : V) : score p A u v=2*m p A u v := by
  have b : ∀ i, piece p A u v i i=0 := by intro i;simp [piece,h.zero]
  obtain ⟨k,r⟩ := parity _ (pieceSwap h u v) b L
  change S L (fun i => S L (fun j => grid p u v i*(A i j*grid p u v j)))=2*k at r
  rw [← internal] at r;unfold m;omega
theorem scorePos (u v : V) : 0≤m p A u v := by
  have r : 0≤score p A u v := by
    rw [internal];apply nn;intro i _;apply nn;intro j _
    have b : ∀ k, 0≤grid p u v k := fun k => Int.mul_nonneg (meetPos ..) (meetPos ..)
    exact Int.mul_nonneg (b i) (Int.mul_nonneg (by have := h.bitA i j;omega) (b j))
  have := twice h u v;omega
theorem devEq (u v : V) : dev p A u v=if K u v=0 then m p A u v-32 else 0 := by
  unfold dev;rw [filterK h];split <;> simp
theorem devLow (u v : V) : -32≤dev p A u v := by
  rw [devEq h];have := scorePos h u v;split <;> omega
theorem halfMean (n : p.lines.ls.length=2850) (u : V) :
    2*S L (fun v => skew p u v*m p A u v)+loss p A u=153664 := by
  have a := conservation h n u
  unfold family at a
  have e : ∀ v, skew p u v*score p A u v=2*(skew p u v*m p A u v) := by
    intro v;rw [twice h,Int.mul_left_comm]
  simp only [e,scale] at a;exact a
theorem vanishMeet (n : p.lines.ls.length=2850) (b : Balanced p A) (u v : V) :
    K u v*residual p A u v=0 := by
  have r := (characterization h n).mpr b u;have a := conservation h n u
  have t : loss p A u=0 := by omega
  exact vanish p.lines _ (lossTerm h n u) t v
theorem doubled (n : p.lines.ls.length=2850) (b : Balanced p A) (u v : V) :
    residual p A u v=2*dev p A u v := by
  have a := splitMass h n u v
  rw [vanishMeet h n b,twice h,Int.mul_left_comm _ 2] at a
  unfold dev;rw [Int.mul_sub,Int.mul_comm _ 32];omega
theorem pointLaw (n : p.lines.ls.length=2850) (b : Balanced p A) (u : V) (w : W) :
    S L (fun v => dev p A u v*p.C v w)=0 := by
  have x := pencilBalance h n b u w
  unfold flux at x;simp only [doubled h n b,Int.mul_assoc,scale] at x;omega
theorem pointSize (n : p.lines.ls.length=2850) (u : V) (w : W) :
    S L (fun v => skew p u v*p.C v w)=49-49*p.C u w := by
  unfold skew tangent
  simp only [Int.sub_mul,Int.one_mul,Int.mul_assoc,sub,scale,delta,pencil h n,column57 h n];omega
theorem pointMean (n : p.lines.ls.length=2850) (b : Balanced p A) (u : V) (w : W) :
    S L (fun v => skew p u v*m p A u v*p.C v w)=1568-1568*p.C u w := by
  have z := pointLaw h n b u w
  have e : ∀ v, dev p A u v*p.C v w=skew p u v*m p A u v*p.C v w-
      32*(skew p u v*p.C v w) := by
    intro v;unfold dev;rw [Int.mul_sub,Int.sub_mul,Int.mul_comm _ 32,Int.mul_assoc 32]
  simp only [e,sub,scale,pointSize h n] at z;omega
theorem devSum (n : p.lines.ls.length=2850) (b : Balanced p A) (u : V) :
    S L (dev p A u)=0 := by
  have x := centered h n u
  rw [show residual p A u=(fun v => 2*dev p A u v) from funext (doubled h n b u),scale] at x
  omega
theorem orthogonal (n : p.lines.ls.length=2850) (b : Balanced p A) (u v : V) :
    S L (fun z => K v z*dev p A u z)=0 := by
  unfold meet;simp only [← right,Int.mul_assoc];rw [swap]
  simp only [scale,Int.mul_comm (p.C _ _) (dev p A u _),pointLaw h n b,constant,Int.mul_zero]
theorem relation (n : p.lines.ls.length=2850) (b : Balanced p A) (u v : V) :
    applyA p A (applyA p A (dev p A u)) v + applyA p A (dev p A u) v=56*dev p A u v := by
  have z := orthogonal h n b u v;rw [application h,devSum h n b] at z;omega
def belt (p : Boundary V W) (u v z : V) := skew p u z*tangent p v z
theorem beltBit (u v z : V) :
    belt p u v z=if K u z=0 ∧ K v z=1 then 1 else 0 := by
  unfold belt tangent;rw [filterK h]
  rcases casesK h v z with ⟨r,t⟩|⟨r,t|t⟩ <;> rw [t] <;>
    simp [eqI,r] <;> split <;> simp_all only [Int.mul_one,Int.mul_zero,if_true,if_false] <;> omega
theorem beltSize (n : p.lines.ls.length=2850) (u v : V) (r : K u v=0) :
    S L (belt p u v)=384 := by
  have e : S L (fun z => skew p u z*K v z)=392 := by
    unfold skew tangent
    simp only [Int.sub_mul,Int.one_mul,Int.mul_assoc,sub,scale,delta,gram h n,totalK h n,
      meetSym v u,r];decide
  have t : ∀ z, belt p u v z=skew p u z*K v z-7*(eqI v z*skew p u z)-
      eqI v z*skew p u z := by
    intro z;unfold belt tangent;rw [Int.mul_sub,Int.mul_left_comm _ 8,Int.mul_comm _ (eqI v z)];omega
  unfold belt at t
  change S L (fun z => skew p u z*tangent p v z)=_
  simp only [t,sub,scale,delta,e,filterK h u v,if_pos r];decide
theorem beltSum (n : p.lines.ls.length=2850) (b : Balanced p A) (u v : V) :
    S L (fun z => belt p u v z*dev p A u z)= -8*dev p A u v := by
  have e : ∀ z, belt p u v z*dev p A u z=K v z*dev p A u z-8*(eqI v z*dev p A u z) := by
    intro z;unfold belt tangent;rw [filterK h,devEq h];split
    · rw [Int.one_mul,Int.sub_mul,Int.mul_assoc]
    · simp
  simp only [e,sub,orthogonal h n b,scale,delta];omega
def outside (p : Boundary V W) (u v z : V) := skew p u z*skew p v z
theorem partition (u v z : V) (r : K u v=0) :
    outside p u v z=skew p u z-belt p u v z-eqI v z := by
  have t : skew p u z*eqI v z=eqI v z := by
    by_cases a : v=z
    · subst z;rw [filterK h,if_pos r,Int.one_mul]
    · simp [eqI,a]
  unfold outside belt
  rw [show skew p v z=1-tangent p v z-eqI v z from rfl,Int.mul_sub,Int.mul_sub,Int.mul_one,t]
theorem farSize (n : p.lines.ls.length=2850) (u v : V) (r : K u v=0) :
    S L (outside p u v)=2016 := by
  rw [show outside p u v=(fun z => skew p u z-belt p u v z-eqI v z) from
    funext (fun z => partition h u v z r)]
  rw [sub,sub,deltaOne,(sizes h n u).2,beltSize h n u v r];decide
theorem farSum (n : p.lines.ls.length=2850) (b : Balanced p A) (u v : V) (r : K u v=0) :
    S L (fun z => outside p u v z*dev p A u z)=7*dev p A u v := by
  have t : ∀ z, skew p u z*dev p A u z=dev p A u z := by
    intro z;rw [filterK h,devEq h];split <;> simp
  simp only [partition h u v _ r,Int.sub_mul,t,sub,delta,devSum h n b,beltSum h n b];omega
def varianceSum (p : Boundary V W) (A : Matrix V) (u : V) :=
  S p.lines.ls (fun z => dev p A u z*dev p A u z)
omit h in
theorem integerSquare (x : Int) : 0≤x*x-x := by
  by_cases t : x≤0
  · have := squarePos x;omega
  have a : 0≤x-1 := by omega
  have := Int.mul_nonneg (show 0≤x by omega) a
  rw [Int.mul_sub,Int.mul_one] at this;exact this
omit h in
theorem lowerSquare (x : Int) : -5*x-6≤x*x := by
  have a := integerSquare (x+3)
  simp only [Int.add_mul,Int.mul_add] at a;omega
def cut (p : Boundary V W) (A : Matrix V) (u v z : V) :=
  dev p A u z-6*(belt p u v z*dev p A u z)-6*belt p u v z+
    eqI v z*(dev p A u v*dev p A u v-dev p A u v)
theorem cutBound (u v z : V) : cut p A u v z≤dev p A u z*dev p A u z := by
  unfold cut;rw [beltBit h]
  by_cases e : v=z
  · subst z;simp [onDiag h,eqI];omega
  rw [show eqI v z=0 from if_neg e,Int.zero_mul,Int.add_zero]
  split
  · have := lowerSquare (dev p A u z);omega
  · have := integerSquare (dev p A u z);omega
theorem variance (n : p.lines.ls.length=2850) (b : Balanced p A) (u v : V) (r : K u v=0) :
    dev p A u v*dev p A u v+47*dev p A u v-2304≤varianceSum p A u := by
  have t := mono L _ _ (fun z _ => cutBound h u v z)
  change S L (cut p A u v)≤varianceSum p A u at t
  unfold cut at t
  rw [add,sub,sub,devSum h n b,scale,beltSum h n b,scale,beltSize h n u v r,right,deltaOne] at t
  omega
def below (p : Boundary V W) (A : Matrix V) (u z : V) :=
  if dev p A u z < 0 then (1:Int) else 0
def lowCount (p : Boundary V W) (A : Matrix V) (u v : V) (w : W) :=
  S p.lines.ls (fun z => p.C z w*(belt p u v z*below p A u z))
theorem perPoint (n : p.lines.ls.length=2850) (b : Balanced p A) (u v : V) (w : W)
    (y : p.C v w=1) :
    S L (fun z => p.C z w*(belt p u v z*dev p A u z))= -dev p A u v := by
  have t : ∀ z, p.C z w*(belt p u v z*dev p A u z)=
      dev p A u z*p.C z w-eqI v z*dev p A u z := by
    intro z
    by_cases a : v=z
    · subst z;simp [beltBit h,onDiag h,eqI,y]
    rw [show eqI v z=0 from if_neg a,Int.zero_mul,Int.sub_zero]
    rcases p.binary z w with x|x
    · simp [x]
    have d := touch h v w y z x
    rw [show eqI v z=0 from if_neg a] at d
    rw [beltBit h,devEq h,d,x];by_cases k : K u z=0 <;> simp [k]
  simp only [t,sub,delta,pointLaw h n b];omega
theorem perCount (n : p.lines.ls.length=2850) (b : Balanced p A) (u v : V) (w : W)
    (y : p.C v w=1) : dev p A u v≤32*lowCount p A u v w := by
  have t : ∀ z, -32*(p.C z w*(belt p u v z*below p A u z))≤
      p.C z w*(belt p u v z*dev p A u z) := by
    intro z;unfold below;rw [beltBit h];have := devLow h u z
    rcases p.binary z w with a|a <;> rw [a] <;> split <;> split <;> omega
  have s := mono L _ _ (fun z _ => t z)
  rw [scale,perPoint h n b u v w y] at s;unfold lowCount;omega
def lowTotal (p : Boundary V W) (A : Matrix V) (u v : V) :=
  S p.lines.ls (fun z => belt p u v z*below p A u z)
theorem collect (u v : V) :
    S p.points.ls (fun w => p.C v w*lowCount p A u v w)=lowTotal p A u v := by
  unfold lowCount lowTotal;simp only [← scale,← Int.mul_assoc];rw [swap]
  congr 1;funext z;rw [right,right,Int.mul_assoc]
  change K v z * (belt p u v z*below p A u z)=_
  rw [beltBit h];split
  · next t => rw [t.2,Int.one_mul]
  · simp
theorem forcing (n : p.lines.ls.length=2850) (b : Balanced p A) (u v : V)
    (r : K u v=0) (a : m p A u v=171) :
    40≤lowTotal p A u v ∧ 23550≤varianceSum p A u ∧
    S L (fun z => belt p u v z*dev p A u z)= -1112 ∧
    S L (fun z => outside p u v z*dev p A u z)=973 := by
  have d : dev p A u v=139 := by rw [devEq h,if_pos r,a];decide
  have e : ∀ w, p.C v w*5≤p.C v w*lowCount p A u v w := by
    intro w;rcases p.binary v w with t|t
    · simp [t]
    have := perCount h n b u v w t;rw [t];omega
  have t := mono p.points.ls _ _ (fun w _ => e w)
  rw [right,weight8 h,collect h] at t
  have z := variance h n b u v r;rw [d] at z
  rw [beltSum h n b,farSum h n b _ _ r,d];omega
#print axioms halfMean
#print axioms pointMean
#print axioms relation
#print axioms beltSize
#print axioms farSize
#print axioms forcing
end Grid
end
end Residue
