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
def piece (p : Boundary V W) (A : Matrix V) (u v i j : V) :=
  grid p u v i*(A i j*grid p u v j)
def leak (p : Boundary V W) (A : Matrix V) (u v : V) (w : W) (i j : V) :=
  piece p A u v i j*(1-p.C i w-p.C j w)
theorem pieceSwap (u v i j : V) : piece p A u v i j=piece p A u v j i := by
  unfold piece;rw [h.sym i j];ac_rfl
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
omit h in
theorem adjoint (s : ∀ i j, A i j=A j i) (x y : V → Int) :
    S L (fun i => applyA p A x i*y i)=S L (fun i => x i*applyA p A y i) := by
  unfold applyA;simp only [← right,← scale];rw [swap]
  congr 1;funext i;congr 1;funext j;rw [s j i];ac_rfl
omit h in
theorem dualGram (u z : V) :
    S L (fun i => grid p u z i*S L (fun j => K i j*grid p u z j))=
      S p.points.ls (fun w => hits p u z w*hits p u z w) := by
  have e : ∀ i, S L (fun j => K i j*grid p u z j)=
      S p.points.ls (fun w => p.C i w*hits p u z w) := by
    intro i;unfold meet hits;simp only [← right,← scale];rw [swap]
    congr 1;funext w;congr 1;funext j;ac_rfl
  simp only [e,← scale];rw [swap];congr 1;funext w
  simp only [← Int.mul_assoc,right];rfl
theorem hitEndpoint (n : p.lines.ls.length=2850) (u z : V) (d : K u z=0) :
    S p.points.ls (fun w => hits p u z w*p.C u w)=64 := by
  have e : ∀ w, hits p u z w*p.C u w=8*p.C u w := by
    intro w;rcases p.binary u w with a|a
    · simp [a]
    have t := endpoint h n u z d w a
    have b : p.C z w=0 := by
      rcases p.binary z w with y|y
      · exact y
      have := incidence u w a z y;omega
    unfold defect at t;rw [a,b] at t;rw [a];omega
  simp only [e,scale,weight8 h];decide
theorem hitSquare (n : p.lines.ls.length=2850) (u z : V) (d : K u z=0) :
    S p.points.ls (fun w => hits p u z w*hits p u z w)=1408+spreadCost p u z := by
  have t := defectNorm h n u z d
  have a : S p.points.ls (hits p u z)=512 := by
    unfold hits;rw [swap];simp only [scale,weight8 h,right,grid64 h n u z d];decide
  have b := hitEndpoint h n u z d
  have c := hitEndpoint h n z u (by rw [meetSym z u];exact d)
  have r : hits p z u=hits p u z := by unfold hits;rw [gridSwap z u]
  rw [r] at c
  unfold defect at t
  simp only [Int.mul_sub,Int.mul_one,Int.mul_left_comm _ 7,sub,scale] at t;omega
structure Pair (p : Boundary V W) where
  u : V
  z : V
  disj : meet p u z=0
namespace Pair
variable (g : Pair p)
def mark := grid p g.u g.z
def b (A : Matrix V) := applyA p A g.mark
def q (v : V) := meet p g.u v+meet p g.z v
def t (A : Matrix V) (v : V) := A g.u v+A g.z v
def a (v : V) := eqI g.u v+eqI g.z v
def c (A : Matrix V) (v : V) := A g.u v*A g.z v
def D (A : Matrix V) := score p A g.u g.z
def count (A : Matrix V) := m p A g.u g.z
theorem distinct : g.u≠g.z := by
  intro r;have a := g.disj;rw [r,onDiag h] at a;contradiction
theorem bit (i : V) : g.mark i=0 ∨ g.mark i=1 := gridBit h _ _ g.disj i
theorem total (n : p.lines.ls.length=2850) : S L g.mark=64 := grid64 h n _ _ g.disj
omit h in
theorem bm : S L (fun i => g.mark i*g.b A i)=g.D A := by
  unfold D b mark applyA;rw [internal];simp only [scale]
theorem moment (n : p.lines.ls.length=2850) :
    S L (fun i => g.b A i*g.b A i)=6272-g.D A-spreadCost p g.u g.z := by
  have t := dualGram (p:=p) g.u g.z
  rw [hitSquare h n _ _ g.disj] at t
  have r : ∀ i, g.mark i*S L (fun j => K i j*g.mark j)=
      56*g.mark i+64*g.mark i-g.mark i*g.b A i-g.mark i*applyA p A (g.b A) i := by
    intro i;rw [application h,g.total h n]
    change g.mark i*(56*g.mark i+64-g.b A i-applyA p A (g.b A) i)=_
    rw [Int.mul_sub,Int.mul_sub,Int.mul_add,Int.mul_comm _ 64]
    rcases g.bit h i with a|a <;> simp [a]
  change S L (fun i => g.mark i*S L (fun j => K i j*g.mark j))=_ at t
  have e : S L (fun i => g.b A i*g.b A i)=S L (fun i => g.mark i*applyA p A (g.b A) i) :=
    adjoint h.sym g.mark (g.b A)
  simp only [r,sub,add,scale,g.total h n,g.bm,← e] at t
  omega
theorem marked (i : V) (x : g.mark i=1) :
    K g.u i=1 ∧ K g.z i=1 := by
  have r := x;unfold mark grid at r
  rcases casesK h g.u i with ⟨l,_⟩|⟨_,l⟩
  · rw [← l,meetSym g.z g.u,g.disj,Int.mul_zero] at r;contradiction
  rcases casesK h g.z i with ⟨y,_⟩|⟨_,y⟩
  · rw [← y,g.disj,Int.zero_mul] at r;contradiction
  rcases l with a|a <;> rcases y with e|e <;> simp [a,e] at r ⊢
theorem qSmall (i : V) (r : g.mark i=0) (x : i≠g.u) (y : i≠g.z) :
    g.q i=0 ∨ g.q i=1 := by
  unfold mark grid at r;unfold q
  have a := small h _ _ x.symm;have b := small h _ _ y.symm
  have := meetPos (p:=p) g.u i;have := meetPos (p:=p) g.z i
  have := Int.mul_eq_zero.mp r;omega
theorem exclusion (v i : V) (r : K v i=1) :
    v≠i ∧ A v i=0 ∧ ∀ j, A v j=1 → A j i=0 := by
  have t : v≠i := by intro x;subst v;rw [onDiag h] at r;contradiction
  have a := h.path v i
  change _+_+K v i=_ at a
  rw [r,show eqI v i=0 from if_neg t] at a
  have b : ∀ j ∈ L, 0≤A v j*A i j := by
    intro j _;rcases h.bitA v j with x|x <;> rcases h.bitA i j with y|y <;> simp [x,y]
  have := nn L _ b;have := h.bitA v i
  refine ⟨t,by omega,?_⟩
  intro j l;rw [h.sym j i];have z := term L _ b j (p.lines.all j)
  rw [l] at z;have := h.bitA i j;omega
theorem bAxis (v : V) (e : ∀ i, g.mark i=1 → K v i=1) : g.b A v=0 := by
  have t : ∀ i, A v i*g.mark i=0 := by
    intro i;rcases g.bit h i with r|r
    · simp [r]
    rw [(exclusion h v i (e i r)).2.1,Int.zero_mul]
  unfold b applyA;simp only [t,constant,Int.mul_zero]
theorem bzero (v : V) (w : g.t A v≠0) : g.b A v=0 := by
  have t : ∀ i, A v i*g.mark i=0 := by
    intro i;rcases g.bit h i with r|r
    · simp [r]
    obtain ⟨x,y⟩ := g.marked h i r
    unfold t at w
    rcases h.bitA g.u v with a|a
    · rw [(exclusion h _ _ y).2.2 v (by have := h.bitA g.z v;omega),Int.zero_mul]
    · rw [(exclusion h _ _ x).2.2 v a,Int.zero_mul]
  unfold b applyA;simp only [t,constant,Int.mul_zero]
theorem response (i : V) : applyA p A g.q i=16-g.q i := by
  unfold applyA q;simp only [Int.mul_add,add,rowQ h];omega
theorem qAxes : g.q g.u=8 ∧ g.q g.z=8 := by
  unfold q;rw [meetSym g.z g.u,g.disj,onDiag h,onDiag h];decide
theorem qSum (n : p.lines.ls.length=2850) : S L g.q=912 := by
  unfold q;rw [add,totalK h n,totalK h n];decide
theorem bSum (n : p.lines.ls.length=2850) : S L (g.b A)=3136 := by
  have t := adjoint (p:=p) h.sym g.mark (fun _ => 1)
  unfold applyA at t;simp only [Int.mul_one,h.regular,right,g.total h n] at t
  exact t
theorem bq (n : p.lines.ls.length=2850) : S L (fun v => g.b A v*g.q v)=896 := by
  unfold b;rw [adjoint h.sym]
  have t : ∀ i, g.mark i*applyA p A g.q i=14*g.mark i := by
    intro i;rw [g.response h];rcases g.bit h i with a|a
    · simp [a]
    obtain ⟨l,r⟩ := g.marked h i a;unfold q;rw [l,r,a];decide
  simp only [t,scale,g.total h n];decide
theorem tSum : S p.lines.ls (g.t A)=98 := by
  unfold t;rw [add,h.regular,h.regular];decide
theorem tq : S p.lines.ls (fun v => g.t A v*g.q v)=16 := by
  unfold t;simp only [Int.add_mul,add]
  change applyA p A g.q g.u + applyA p A g.q g.z=_;rw [g.response h,g.response h,(g.qAxes h).1,(g.qAxes h).2];decide
theorem cSum : S p.lines.ls (g.c A)=1-A g.u g.z := by
  have w := h.path g.u g.z
  change S p.lines.ls (g.c A)+_+meet p g.u g.z=_ at w
  rw [g.disj,show eqI g.u g.z=0 from if_neg (g.distinct h)] at w;omega
theorem atSum : S p.lines.ls (fun v => g.a v*g.t A v)=2*A g.u g.z := by
  unfold a;simp only [Int.add_mul,add,delta];unfold t;rw [h.zero,h.zero,h.sym g.z g.u];omega
omit h in
theorem consecutive (x : Int) : 0≤x*(x-1) := by
  by_cases e : 1≤x
  · exact Int.mul_nonneg (by omega) (by omega)
  have t := Int.mul_nonneg (show 0≤ -x by omega) (show 0≤ -(x-1) by omega)
  simpa [Int.neg_mul,Int.mul_neg] using t
def bill (A : Matrix V) (v : V) :=
  3*g.b A v-2+2*g.q v-2*(g.b A v*g.q v)+2*g.t A v-2*g.c A v-
  2*(g.t A v*g.q v)-14*g.a v+14*(g.a v*g.t A v)+12*(g.mark v*g.b A v)-32*g.mark v
def waste (A : Matrix V) (v : V) := g.b A v*g.b A v-g.bill A v
theorem wasteIn (i : V) (r : g.mark i=1) :
    g.waste A i=(g.b A i-5)*(g.b A i-5-1) := by
  obtain ⟨x,y⟩ := g.marked h i r
  obtain ⟨l,a,_⟩ := exclusion h _ _ x
  obtain ⟨k,d,_⟩ := exclusion h _ _ y
  unfold waste bill q Pair.a t c
  rw [x,y,r,show eqI g.u i=0 from if_neg l,show eqI g.z i=0 from if_neg k,a,d]
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm (g.b A _) 5];omega
theorem minor (v : V) : 0≤g.waste A v := by
  rcases g.bit h v with r|r
  case inr => rw [g.wasteIn h v r];exact consecutive _
  unfold waste bill;rw [r]
  by_cases x : v=g.u
  · subst v;rw [(g.qAxes h).1,g.bAxis h _ (fun i l => (g.marked h i l).1)];unfold a t c
    simp only [eqI,(g.distinct h).symm,if_true,if_false,h.zero];omega
  by_cases y : v=g.z
  · subst v;rw [(g.qAxes h).2,g.bAxis h _ (fun i l => (g.marked h i l).2)];unfold a t c
    simp only [eqI,g.distinct h,if_true,if_false,h.zero];omega
  have z : g.a v=0 := by simp [a,eqI,Ne.symm x,Ne.symm y]
  rw [z]
  have d : 0≤g.c A v := by
    unfold c;rcases h.bitA g.u v with a|a <;> rcases h.bitA g.z v with b|b <;> simp [a,b]
  rcases g.qSmall h v r x y with e|e
  · rw [e]
    by_cases w : g.t A v=0
    · have r := consecutive (g.b A v-1)
      simp only [Int.sub_mul,Int.mul_sub,Int.mul_one,Int.one_mul] at r;omega
    · rw [g.bzero h v w];unfold t c
      rcases h.bitA g.u v with a|a <;> rcases h.bitA g.z v with b|b <;> rw [a,b] <;> decide
  · rw [e];have z := consecutive (g.b A v);rw [Int.mul_sub,Int.mul_one] at z;omega
theorem budget (n : p.lines.ls.length=2850) :
    S L (g.waste A)+spreadCost p g.u g.z+26*g.count A+30*A g.u g.z=4446 := by
  have r : S L (g.bill A)=1826+30*A g.u g.z+12*g.D A := by
    have z : S L g.a=2 := by unfold a;rw [add,deltaOne,deltaOne];decide
    unfold bill
    simp only [sub,add,scale,constant,n,g.bSum h n,g.qSum h n,g.bq h n,g.tSum h,
      g.cSum h,g.tq h,z,g.atSum h,g.bm,g.total h n]
    omega
  have a : g.D A=2*g.count A := twice h _ _
  unfold waste;rw [sub,r,g.moment h n];omega
omit h in
theorem sq (x : Int) : 0≤x*x := by
  by_cases t : 0≤x
  · exact Int.mul_nonneg t t
  have r : 0≤ -x := by omega
  simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using Int.mul_nonneg r r
omit h in
theorem cost : 0≤spreadCost p g.u g.z := nn _ _ (fun _ _ => sq _)
theorem upper (n : p.lines.ls.length=2850) :
    g.count A≤171-2*A g.u g.z ∧ S L (g.waste A)≤4446-26*g.count A-30*A g.u g.z := by
  have := g.cost;have := g.budget h n;have := h.bitA g.u g.z
  have := nn L _ (fun v _ => g.minor h v);omega
variable (f : Pair p)
def overlap (i : V) := g.mark i*f.mark i
def commonDeg (A : Matrix V) := applyA p A (g.overlap f)
theorem overlapBit (i : V) : g.overlap f i=0 ∨ g.overlap f i=1 := by
  unfold overlap
  rcases g.bit h i with x|x <;> rcases f.bit h i with y|y <;> simp [x,y]
theorem both (i : V) (r : g.overlap f i=1) : g.mark i=1 ∧ f.mark i=1 := by
  unfold overlap at r;rcases g.bit h i with x|x <;> rcases f.bit h i with y|y <;> simp [x,y] at r ⊢
theorem overlapWeight (a : g.u=f.u) (i : V) :
    g.overlap f i=g.mark i*K f.z i := by
  rcases g.bit h i with b|b
  · simp [overlap,b]
  have t := (g.marked h i b).1
  unfold overlap;rw [b,Int.one_mul,Int.one_mul]
  change K f.u i*K f.z i=_
  rw [← a,t,Int.one_mul]
omit h in
theorem hitsColumn (v : V) :
    S L (fun i => g.mark i*K v i)=S p.points.ls (fun w => hits p g.u g.z w*p.C v w) := by
  unfold mark meet hits;simp only [← scale,← right];rw [swap]
  congr 1;funext w;congr 1;funext i;ac_rfl
theorem unionBound (a : g.u=f.u) (i : V) (o : g.overlap f i=1) :
    g.b A i+f.b A i≤7+g.commonDeg f A i := by
  have y : ∀ j, g.mark j+f.mark j≤K g.u j+g.overlap f j := by
    intro j
    have := meetPos (p:=p) g.u j
    unfold overlap
    rcases g.bit h j with x|x
    · rcases f.bit h j with z|z
      · rw [x,z];omega
      · have r := (f.marked h j z).1;rw [x,z,a,r];decide
    · have r := (g.marked h j x).1;rw [x,r];omega
  have t := mono L (fun j => A i j*(g.mark j+f.mark j))
      (fun j => A i j*(K g.u j+g.overlap f j)) (by
    intro j _;rcases h.bitA i j with k|k <;> simp only [k,Int.zero_mul,Int.one_mul] <;>
      first | exact y j | omega)
  have z := (g.marked h i (g.both h f i o).1).1
  simp only [Int.mul_add,add,rowQ h,z] at t
  exact t
theorem localPath (i k : V) :
    S L (fun j => A i j*g.overlap f j*A j k) ≤
      1-A i k+eqI i k*(g.commonDeg f A i-1) := by
  by_cases r : i=k
  · subst k
    have t : ∀ j, A i j*g.overlap f j*A j i=A i j*g.overlap f j := by
      intro j;rw [h.sym j i];rcases h.bitA i j with a|a <;> simp [a]
    simp only [t,show eqI i i=1 from if_pos rfl,h.zero];unfold commonDeg applyA;omega
  have t : ∀ j, A i j*g.overlap f j*A j k≤A i j*A k j := by
    intro j;rw [h.sym j k]
    rcases g.overlapBit h f j with a|a
    · rcases h.bitA i j with b|b <;> rcases h.bitA k j with c|c <;> rw [a,b,c] <;> decide
    · rw [a,Int.mul_one];omega
  have s := mono L _ _ (fun j _ => t j)
  have u := h.path i k;change _+_+K i k=_ at u
  rw [show eqI i k=0 from if_neg r] at u ⊢
  have := meetPos (p:=p) i k;omega
theorem twoStep (i : V) (o : g.overlap f i=1) :
    S L (fun j => A i j*g.overlap f j*g.commonDeg f A j)≤S L (g.overlap f)-1 := by
  have t := mono L (fun k => S L (fun j => A i j*g.overlap f j*A j k)*g.overlap f k)
      (fun k => (1-A i k+eqI i k*(g.commonDeg f A i-1))*g.overlap f k) (by
    intro k _;exact Int.mul_le_mul_of_nonneg_right (g.localPath h f i k)
      (by have := g.overlapBit h f k;omega))
  have a : S L (fun k => S L (fun j => A i j*g.overlap f j*A j k)*g.overlap f k)=
      S L (fun j => A i j*g.overlap f j*g.commonDeg f A j) := by
    simp only [← right,Int.mul_assoc];rw [swap]
    unfold commonDeg applyA;simp only [scale]
  rw [a] at t
  simp only [Int.add_mul,Int.sub_mul,Int.one_mul,Int.mul_assoc,add,sub,delta,o,Int.mul_one] at t
  simp only [Int.mul_assoc];unfold commonDeg applyA at t ⊢;omega
def star (w : W) (i : V) := g.overlap f i*p.C i w
theorem starBit (w : W) (i : V) : g.star f w i=0 ∨ g.star f w i=1 := by
  unfold star;rcases g.overlapBit h f i with x|x <;>
    rcases p.binary i w with y|y <;> simp [x,y]
theorem starEight (n : p.lines.ls.length=2850) (a : g.u=f.u)
    (w : W) (x : p.C g.z w=1) (y : p.C f.z w=1) : S L (g.star f w)=8 := by
  have t : ∀ i, g.star f w i=g.mark i*p.C i w := by
    intro i;unfold star;rw [g.overlapWeight h f a]
    rcases p.binary i w with r|r
    · simp [r]
    by_cases z : f.z=i
    · subst i;unfold mark grid;rw [a,f.disj];simp
    rw [touch h f.z w y i r];simp [eqI,z]
  have b := endpoint h n g.z g.u (by rw [meetSym g.z g.u,g.disj]) w x
  rw [defectSwap] at b
  have k : p.C g.u w=0 := by
    rcases p.binary g.u w with c|c
    · exact c
    have := incidence g.u w c g.z x;have := g.disj;omega
  unfold defect at b;rw [x,k] at b
  rw [funext t];change hits p g.u g.z w=_;omega
theorem starBound (w : W) (j : V) :
    applyA p A (g.star f w) j≤1-p.C j w := by
  have t : ∀ i, A j i*g.star f w i≤A j i*p.C i w := by
    intro i;unfold star
    rcases g.overlapBit h f i with a|a <;> rcases h.bitA j i with b|b <;>
      rcases p.binary i w with c|c <;> rw [a,b,c] <;> decide
  have := mono L _ _ (fun i _ => t i);have := h.spread j w;unfold applyA;omega
theorem starDegree (w : W) :
    S L (fun i => g.star f w i*g.commonDeg f A i)≤S L (g.overlap f)-S L (g.star f w) := by
  have t : ∀ j, applyA p A (g.star f w) j*g.overlap f j≤g.overlap f j-g.star f w j := by
    intro j;have z := g.starBound h f w j;unfold star at z ⊢
    rcases g.overlapBit h f j with a|a <;> rw [a] <;> omega
  have z := mono L _ _ (fun j _ => t j)
  rw [adjoint h.sym,sub] at z;exact z
def inside (A : Matrix V) := S p.lines.ls (fun i => g.overlap f i*g.commonDeg f A i)
def Separated (p : Boundary V W) (A : Matrix V) : Prop :=
  ∀ i j, A i j=1 → ∀ w, defect p i j w=0
theorem outsideHit (s : Separated p A) (i j : V) (r : A i j=1)
    (v z : V) (d : v≠z) (w : W) (x : p.C v w=1) (y : p.C z w=1)
    (l : grid p i j v=1) (k : grid p i j z=1) :
    p.C i w=1 ∨ p.C j w=1 := by
  have t := atLeastTwo p.lines (fun q => grid p i j q*p.C q w)
    (by intro q;dsimp only;have := gridBit h i j (skewEdge h _ _ r) q
        rcases p.binary q w with a|a <;> rw [a] <;> omega)
    v z d (by dsimp only;rw [l,x];decide) (by dsimp only;rw [k,y];decide)
  change 2≤hits p i j w at t
  have := s i j r w;unfold defect at this;have := p.binary i w;have := p.binary j w;omega
theorem coveredEdge (s : Separated p A) (l : g.z≠f.z)
    (w : W) (x : p.C g.z w=1) (y : p.C f.z w=1)
    (i j : V) (r : A i j=1) (a : g.overlap f i=1) (b : g.overlap f j=1) :
    p.C i w+p.C j w=1 := by
  obtain ⟨i₁,i₂⟩ := g.both h f i a
  obtain ⟨j₁,j₂⟩ := g.both h f j b
  have t : grid p i j g.z=1 := by
    unfold grid;rw [meetSym i g.z,meetSym j g.z,(g.marked h i i₁).2,(g.marked h j j₁).2];decide
  have u : grid p i j f.z=1 := by
    unfold grid;rw [meetSym i f.z,meetSym j f.z,(f.marked h i i₂).2,(f.marked h j j₂).2];decide
  rcases outsideHit h s i j r g.z f.z l w x y t u with v|v
  · rw [v,adjacentOff h _ _ r w v];decide
  · rw [v,adjacentOff h j i ((h.sym _ _).trans r) w v];decide
theorem splitInside (s : Separated p A) (l : g.z≠f.z)
    (w : W) (x : p.C g.z w=1) (y : p.C f.z w=1) :
    g.inside f A=2*S L (fun i => g.star f w i*g.commonDeg f A i) := by
  have a : ∀ i j, g.overlap f i*(A i j*g.overlap f j)=
      g.star f w i*(A i j*g.overlap f j)+g.overlap f i*(A i j*g.star f w j) := by
    intro i j
    unfold star
    rcases h.bitA i j with r|r
    · simp [r]
    rcases g.overlapBit h f i with t|t
    · simp [t]
    rcases g.overlapBit h f j with k|k
    · simp [k]
    have := g.coveredEdge h f s l w x y i j r t k;rw [t,r,k];omega
  have z : ∀ i, g.overlap f i*g.commonDeg f A i=
      g.star f w i*g.commonDeg f A i+g.overlap f i*applyA p A (g.star f w) i := by
    intro i;have v := congrArg (S L) (funext (a i));rw [add,scale,scale,scale] at v;exact v
  have b : S L (fun i => g.overlap f i*applyA p A (g.star f w) i)=
      S L (fun i => g.star f w i*g.commonDeg f A i) := by
    rw [← adjoint h.sym];unfold commonDeg;congr 1;funext i;rw [Int.mul_comm]
  unfold inside;simp only [z,add,b];omega
def Exact (p : Boundary V W) : Prop :=
  ∀ i j, meet p i j=0 → ∀ w, defect p i j w=0
def Dense (A : Matrix V) : Prop := 170≤g.count A+A g.u g.z
def totalWaste (A : Matrix V) := S p.lines.ls (g.waste A)
theorem rich (n : p.lines.ls.length=2850) (b : g.Dense A) :
    g.totalWaste A≤26 ∧ 2616≤8*g.D A-4*g.totalWaste A := by
  have y : g.D A=2*g.count A := twice h _ _
  have := g.upper h n;have := h.bitA g.u g.z;unfold Dense at b
  unfold totalWaste;omega
theorem overlapSize (s : Exact p) (a : g.u=f.u) :
    S L (g.overlap f)=8+7*K g.z f.z := by
  have d : K g.u f.z=0 := by rw [a,f.disj]
  have x : hits p g.u g.z=(fun w => 1+7*p.C g.u w+7*p.C g.z w) := by
    funext w;have z := s _ _ g.disj w;unfold defect at z;omega
  rw [funext (g.overlapWeight h f a),g.hitsColumn,x]
  unfold meet at d ⊢
  simp only [Int.add_mul,Int.one_mul,Int.mul_assoc,add,scale,weight8 h,d];omega
theorem tangentCost (i : V) (r : g.mark i=1) : 10-2*g.b A i≤g.waste A i := by
  rw [g.wasteIn h i r]
  have t := consecutive (g.b A i-4)
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm (g.b A i) 5,Int.mul_comm (g.b A i) 4] at t ⊢
  omega
theorem pointPair (a : g.u=f.u) (i : V) :
    6*g.overlap f i-2*(g.overlap f i*g.commonDeg f A i)≤g.waste A i+f.waste A i := by
  rcases g.overlapBit h f i with r|r
  · have := g.minor h i;have := f.minor h i;rw [r];omega
  obtain ⟨x,y⟩ := g.both h f i r
  have := g.tangentCost h i x;have := f.tangentCost h i y;have := g.unionBound h f a i r
  rw [r];omega
theorem mutualCost (a : g.u=f.u) :
    6*S L (g.overlap f)-2*g.inside f A≤g.totalWaste A+f.totalWaste A := by
  have z := mono L _ _ (fun i _ => g.pointPair h f a i)
  rw [sub,scale,scale,add] at z;exact z
theorem skewDense (n : p.lines.ls.length=2850) (s : Exact p) (a : g.u=f.u)
    (d : g.z≠f.z) (x : g.Dense A) (y : f.Dense A) : K g.z f.z=0 := by
  rcases casesK h g.z f.z with ⟨u,_⟩|⟨_,r|r⟩
  · contradiction
  · exact r
  obtain ⟨w,l,k⟩ := common _ _ r
  have sp : Separated p A := fun i j e => s i j (skewEdge h i j e)
  have := g.overlapSize h f s a
  have := g.starEight h f n a w l k;have := g.starDegree h f w
  have := g.splitInside h f sp d w l k;have := g.mutualCost h f a
  have := g.rich h n x;have := f.rich h n y;omega
theorem squareRow (size : S L (g.overlap f)=8) (i : V) :
    g.overlap f i*applyA p A (fun j => g.overlap f j*g.commonDeg f A j) i≤
      7*g.overlap f i := by
  rcases g.overlapBit h f i with o|o
  · rw [o];omega
  have t := g.twoStep h f i o
  simp only [Int.mul_assoc,size] at t
  unfold applyA;rw [o,Int.one_mul];exact t
theorem squareTotal (size : S L (g.overlap f)=8) :
    S L (fun i => g.overlap f i*(g.commonDeg f A i*g.commonDeg f A i))≤56 := by
  have t := mono L _ _ (fun i _ => g.squareRow h f size i)
  rw [scale,size,← adjoint h.sym] at t
  have e : ∀ i, applyA p A (g.overlap f) i*(g.overlap f i*g.commonDeg f A i)=
      g.overlap f i*(g.commonDeg f A i*g.commonDeg f A i) := by
    intro i;unfold commonDeg;rw [Int.mul_left_comm]
  simp only [e] at t;exact t
theorem edgeCap (size : S L (g.overlap f)=8) : g.inside f A≤20 := by
  have z : ∀ i, 5*(g.overlap f i*g.commonDeg f A i)-6*g.overlap f i≤
      g.overlap f i*(g.commonDeg f A i*g.commonDeg f A i) := by
    intro i
    have t := consecutive (g.commonDeg f A i-2)
    simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm (g.commonDeg f A i) 2] at t
    rcases g.overlapBit h f i with o|o <;> rw [o] <;> omega
  have t := mono L _ _ (fun i _ => z i);rw [sub,scale,scale,size] at t
  have := g.squareTotal h f size;unfold inside;omega
#print axioms skewDense
#print axioms edgeCap
end Pair
structure Batch (p : Boundary V W) (I : Type) where
  ids : Universe I
  u : V
  G : I → Pair p
  same : ∀ x, (G x).u=u
  different : ∀ x y, x≠y → (G x).z≠(G y).z
namespace Batch
variable {I : Type} (B : Batch p I)
def Dense (A : Matrix V) := ∀ x, (B.G x).Dense A
def k : Int := B.ids.ls.length
def t (i : V) := S B.ids.ls (fun x => (B.G x).mark i)
def d (A : Matrix V) (i : V) := S B.ids.ls (fun x => (B.G x).mark i*(B.G x).b A i)
def w (A : Matrix V) (i : V) := S B.ids.ls (fun x => (B.G x).mark i*(B.G x).waste A i)
def r (i j : V) := S B.ids.ls (fun x => (B.G x).mark i*(B.G x).mark j)
def repeated (A : Matrix V) (i : V) :=
  S p.lines.ls (fun j => A i j*(B.r i j*(B.r i j-1)))
variable (n : p.lines.ls.length=2850) (s : Pair.Exact p) (a : B.Dense A)
include n s a
theorem separate (x y : I) (l : x≠y) : K (B.G x).z (B.G y).z=0 :=
  (B.G x).skewDense h (B.G y) n s (by rw [B.same,B.same]) (B.different x y l) (a x) (a y)
theorem overlap (x y : I) (l : x≠y) : S L ((B.G x).overlap (B.G y))=8 := by
  rw [(B.G x).overlapSize h (B.G y) s (by rw [B.same,B.same]),B.separate h n s a x y l];decide
theorem pointBound (w : W) :
    S B.ids.ls (fun x => p.C (B.G x).z w)≤1-p.C B.u w := by
  rcases p.binary B.u w with b|b
  · rw [b];apply Classical.byContradiction;intro t
    obtain ⟨x,y,l,u,v⟩ := two B.ids _ (fun x => p.binary (B.G x).z w) (by omega)
    have := incidence _ w u _ v;have := B.separate h n s a x y l;omega
  have r : ∀ x, p.C (B.G x).z w=0 := by
    intro x;rcases p.binary (B.G x).z w with c|c
    · exact c
    have := incidence _ w b _ c;have d := (B.G x).disj;rw [B.same] at d;omega
  simp only [r,constant,Int.mul_zero,b];omega
theorem axisBound : B.k≤49 := by
  have t := mono p.points.ls _ _ (fun w _ => B.pointBound h n s a w)
  rw [swap,sub,constant,sizePoints h n,weight8 h] at t
  simp only [weight8 h,constant] at t;unfold k;omega
theorem multiplicity (i : V) (z : K B.u i=1) : B.t i≤7 := by
  have e : ∀ x, (B.G x).mark i=K (B.G x).z i := by
    intro x;unfold Pair.mark grid;rw [B.same,z,Int.one_mul]
  have t := mono p.points.ls (fun w => S B.ids.ls (fun x => p.C (B.G x).z w)*p.C i w)
      (fun w => (1-p.C B.u w)*p.C i w) (by
    intro w _;exact Int.mul_le_mul_of_nonneg_right (B.pointBound h n s a w)
      (by have := p.binary i w;omega))
  simp only [← right,Int.sub_mul,Int.one_mul,sub,weight8 h] at t
  rw [swap] at t
  unfold Batch.t;simp only [e];unfold meet at z ⊢;omega
omit n s a in
theorem out (i : V) (z : K B.u i≠1) (x : I) : (B.G x).mark i=0 := by
  rcases (B.G x).bit h i with b|b
  · exact b
  have := ((B.G x).marked h i b).1;rw [B.same] at this;contradiction
omit n s a in
theorem nonneg (i : V) : 0≤B.t i :=
  nn B.ids.ls _ (fun x _ => by have := (B.G x).bit h i;omega)
omit s a in
theorem total : S L B.t=64*B.k := by
  unfold t k;rw [swap];simp only [Pair.total h _ n,constant,Int.mul_comm _ 64]
omit s in
theorem score : 2616*B.k≤8*S L (B.d A)-4*S L (B.w A) := by
  have t : ∀ x, 2616≤8*(B.G x).D A-4*S L (fun i => (B.G x).mark i*(B.G x).waste A i) := by
    intro x
    have y := ((B.G x).rich h n (a x)).2
    have e := mono L (fun i => (B.G x).mark i*(B.G x).waste A i) ((B.G x).waste A)
      (by intro i _;dsimp only;have := (B.G x).minor h i
          rcases (B.G x).bit h i with b|b <;> rw [b] <;> omega)
    unfold Pair.totalWaste at y;omega
  have z := mono B.ids.ls _ _ (fun x _ => t x)
  rw [constant,sub,scale,scale,Int.mul_comm _ 2616] at z
  unfold k d w;rw [swap,swap L B.ids.ls];simp only [Pair.bm];exact z
omit h n a s in
theorem expandT (i : V) : B.t i*B.t i=
    S B.ids.ls (fun x => S B.ids.ls (fun y => (B.G x).overlap (B.G y) i)) := by
  unfold t Pair.overlap;rw [← right];simp only [scale]
omit s a in
omit n in
theorem selfOverlap (x : I) : (B.G x).overlap (B.G x)=(B.G x).mark := by
  funext i;unfold Pair.overlap;rcases (B.G x).bit h i with z|z <;> simp [z]
theorem pairCount : S L (fun i => B.t i*(B.t i-1))=8*(B.k*(B.k-1)) := by
  have e : ∀ x y, S L ((B.G x).overlap (B.G y))=8+56*eqI x y := by
    intro x y;by_cases l : x=y
    · subst y;rw [B.selfOverlap h,(B.G x).total h n,show eqI x x=1 from if_pos rfl];decide
    rw [B.overlap h n s a x y l,show eqI x y=0 from if_neg l];decide
  have t : ∀ x, S L (fun i => S B.ids.ls (fun y => (B.G x).overlap (B.G y) i))=8*B.k+56 := by
    intro x;rw [swap];simp only [e,add,constant,scale,deltaOne];unfold k;omega
  simp only [Int.mul_sub,Int.mul_one,sub,B.total h n,B.expandT]
  rw [swap];simp only [t,constant];unfold k
  simp only [Int.mul_add,Int.mul_sub,Int.mul_one,Int.mul_left_comm _ 8];omega
omit h n s a in
theorem expandR (i j : V) : B.r i j*B.r i j=
    S B.ids.ls (fun x => S B.ids.ls (fun y =>
      (B.G x).overlap (B.G y) i*(B.G x).overlap (B.G y) j)) := by
  unfold r Pair.overlap;rw [← right];simp only [← scale]
  congr 1;funext x;congr 1;funext y;ac_rfl
omit h n s a in
theorem weightR (i : V) : S L (fun j => A i j*B.r i j)=B.d A i := by
  unfold r d Pair.b applyA;simp only [← scale];rw [swap]
  congr 1;funext x;congr 1;funext j;rw [Int.mul_left_comm]
omit n s a in
theorem diagonal (x : I) : (B.G x).inside (B.G x) A=(B.G x).D A := by
  unfold Pair.inside Pair.commonDeg;rw [B.selfOverlap h];exact (B.G x).bm
omit h n s a in
theorem rowCross (i : V) :
    S L (fun j => A i j*(B.r i j*B.r i j))=
    S B.ids.ls (fun x => S B.ids.ls (fun y =>
      (B.G x).overlap (B.G y) i*(B.G x).commonDeg (B.G y) A i)) := by
  simp only [B.expandR,← scale];rw [swap]
  congr 1;funext x;rw [swap];congr 1;funext y
  unfold Pair.commonDeg applyA;rw [← scale];congr 1;funext j;rw [Int.mul_left_comm]
omit h n s a in
theorem repeatedSum :
    S L (B.repeated A)=S B.ids.ls (fun x => S B.ids.ls (fun y =>
      (B.G x).inside (B.G y) A)-(B.G x).D A) := by
  have t : S L (B.d A)=S B.ids.ls (fun x => (B.G x).D A) := by
    unfold d;rw [swap];simp only [Pair.bm]
  unfold repeated;simp only [Int.mul_sub,Int.mul_one,sub,B.weightR,B.rowCross,t]
  rw [swap];congr 1;congr 1;funext x;rw [swap];rfl
theorem repeatedUpper : S L (B.repeated A)≤20*(B.k*(B.k-1)) := by
  have z : ∀ x, S B.ids.ls (fun y => (B.G x).inside (B.G y) A)-(B.G x).D A≤20*(B.k-1) := by
    intro x
    have t : ∀ y, (B.G x).inside (B.G y) A≤20+eqI x y*((B.G x).D A-20) := by
      intro y;by_cases l : x=y
      · subst y;rw [B.diagonal h x,show eqI x x=1 from if_pos rfl];omega
      rw [show eqI x y=0 from if_neg l,Int.zero_mul,Int.add_zero]
      exact (B.G x).edgeCap h (B.G y) (B.overlap h n s a x y l)
    have u := mono B.ids.ls _ _ (fun y _ => t y)
    rw [add,constant,right,deltaOne] at u;unfold k;omega
  have t := mono B.ids.ls _ _ (fun x _ => z x)
  rw [constant,Int.mul_left_comm _ 20] at t;rw [B.repeatedSum];exact t
omit n s a in
theorem linearCost (i : V) (c : Int) :
    (2*c-10)*B.d A i+(30-c*(c+1))*B.t i ≤ B.w A i := by
  have r : ∀ x, (2*c-10)*((B.G x).mark i*(B.G x).b A i)+(30-c*(c+1))*(B.G x).mark i≤
      (B.G x).mark i*(B.G x).waste A i := by
    intro x;rcases (B.G x).bit h i with e|e
    · simp [e]
    rw [(B.G x).wasteIn h i e,e,Int.one_mul,Int.one_mul]
    have z := Pair.consecutive ((B.G x).b A i-c)
    simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_one,Int.mul_assoc,
      Int.mul_comm ((B.G x).b A i) c,Int.mul_comm ((B.G x).b A i) 5] at z ⊢
    omega
  have t := mono B.ids.ls _ _ (fun x _ => r x)
  rw [add,scale,scale] at t;exact t
omit n s a in
theorem lineWeight (i j : V) : B.r i j*tangent p B.u j=B.r i j := by
  unfold r;rw [← right];congr 1;funext x
  rcases (B.G x).bit h j with y|y
  · simp [y]
  have z := ((B.G x).marked h j y).1;rw [B.same] at z
  have t := (Pair.exclusion h _ _ z).1;unfold tangent;simp [z,eqI,t]
omit n s a in
theorem seven (i : V) (z : K B.u i=1) :
    S L (fun j => A i j*tangent p B.u j)=7 := by
  have t := (Pair.exclusion h _ _ z).2.1
  unfold tangent;simp only [Int.mul_sub,Int.mul_left_comm _ 8,Int.mul_comm (A i _) (eqI B.u _),
    sub,scale,delta,rowQ h,z,h.sym i B.u,t];decide
omit n s a in
theorem linearRep (i : V) (z : K B.u i=1) (c : Int) :
    2*c*B.d A i-7*(c*(c+1))≤B.repeated A i := by
  have t : ∀ j, 2*c*(A i j*B.r i j)-(A i j*tangent p B.u j)*(c*(c+1))≤
      A i j*(B.r i j*(B.r i j-1)) := by
    intro j
    rcases h.bitA i j with y|y
    · simp [y]
    rw [y,Int.one_mul,Int.one_mul,Int.one_mul]
    by_cases a : K B.u j=1
    · have e := (Pair.exclusion h _ _ a).1
      have l : tangent p B.u j=1 := by simp [tangent,eqI,e,a]
      rw [l,Int.one_mul]
      have u := Pair.consecutive (B.r i j-c)
      simp only [Int.mul_add,Int.mul_sub,Int.sub_mul,Int.mul_one,Int.mul_assoc,Int.mul_comm (B.r i j) c] at u ⊢
      omega
    · have d : B.r i j=0 := by unfold r;simp only [B.out h j a,Int.mul_zero,constant]
      have l : tangent p B.u j=0 := by
        unfold tangent;rcases casesK h B.u j with ⟨u,v⟩|⟨u,v|v⟩
        · rw [v,show eqI B.u j=1 from if_pos u];decide
        · rw [v,show eqI B.u j=0 from if_neg u];decide
        · contradiction
      simp [d,l]
  have u := mono L _ _ (fun j _ => t j)
  rw [sub,scale,B.weightR,right,B.seven h i z] at u;exact u
omit h n s a in
theorem certificate (x d w r : Int) (l : 0≤x) (u : x≤7)
    (p : ∀ c : Int, (2*c-10)*d+(30-c*(c+1))*x≤w)
    (q : ∀ c : Int, 2*c*d-7*(c*(c+1))≤r) :
    8*d+9*(x*(x-1))≤4*w+4*r+21+27*x := by
  have e : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 := by omega
  have := p 6;have := p 5;have := p 4;have := p 3
  have := q 0;have := q 1;have := q 2;have := q 3
  rcases e with e|e|e|e|e|e|e|e <;> rw [e] <;> omega
theorem estimate (i : V) :
    8*B.d A i+9*(B.t i*(B.t i-1))≤
    4*B.w A i+4*B.repeated A i+21*tangent p B.u i+27*B.t i := by
  by_cases y : K B.u i=1
  · have e := (Pair.exclusion h _ _ y).1
    rw [show tangent p B.u i=1 by simp [tangent,eqI,e,y],Int.mul_one]
    exact certificate _ _ _ _ (B.nonneg h i) (B.multiplicity h n s a i y)
      (B.linearCost h i) (B.linearRep h i y)
  have z : tangent p B.u i=0 := by
    unfold tangent;rcases casesK h B.u i with ⟨u,v⟩|⟨u,v|v⟩
    · rw [v,show eqI B.u i=1 from if_pos u];decide
    · rw [v,show eqI B.u i=0 from if_neg u];decide
    · contradiction
  unfold d t w repeated r;simp [B.out h i y,constant,z]
theorem quadratic :
    8*(B.k*(B.k-1))-888*B.k+9408≥0 := by
  have t := mono L _ _ (fun i _ => B.estimate h n s a i)
  simp only [add,scale,B.total h n,B.pairCount h n s a,(sizes h n B.u).1] at t
  have := B.score h n a;have := B.repeatedUpper h n s a;omega
theorem eleven : B.ids.ls.length≤11 := by
  have u := B.axisBound h n s a
  have t := B.quadratic h n s a
  apply Classical.byContradiction;intro x
  have l : 12≤B.k := by unfold k;omega
  have z := Int.mul_nonneg (show 0≤B.k-12 by omega) (show 0≤49-B.k by omega)
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub] at z
  rw [Int.mul_sub B.k,Int.mul_one] at t
  rw [Int.mul_comm B.k 49] at z;omega
#print axioms pairCount
#print axioms repeatedUpper
#print axioms eleven
theorem floorRepeats (e : B.k=11) : 2070≤S L (B.repeated A) := by
  have t := mono L _ _ (fun i _ => B.estimate h n s a i)
  simp only [add,scale,B.total h n,B.pairCount h n s a,(sizes h n B.u).1,e] at t
  have z := B.score h n a;rw [e] at z;omega
theorem heavyPairs (e : B.k=11) :
    45≤S B.ids.ls (fun x => S B.ids.ls (fun y =>
      if x=y then (0:Int) else if (B.G x).inside (B.G y) A=20 then 1 else 0)) := by
  let big (x y : I) : Int := if x=y then 0 else if (B.G x).inside (B.G y) A=20 then 1 else 0
  have t : ∀ x y, (B.G x).inside (B.G y) A≤
      18+2*big x y+eqI x y*((B.G x).D A-18) := by
    intro x y;by_cases d : x=y
    · subst y;rw [B.diagonal h];simp [big,eqI];omega
    have z := (B.G x).edgeCap h (B.G y) (B.overlap h n s a x y d)
    let o := (B.G x).overlap (B.G y)
    let R := fun i j => o i*(A i j*o j)
    have sy : ∀ i j, R i j=R j i := by intro i j;unfold R;rw [h.sym i j];ac_rfl
    obtain ⟨l,v⟩ := parity R sy (by intro i;simp [R,h.zero]) L
    have k : (B.G x).inside (B.G y) A=2*l := by
      unfold Pair.inside Pair.commonDeg applyA;unfold R o at v;simp only [scale] at v;exact v
    simp only [big,eqI,if_neg d,Int.zero_mul,Int.add_zero];split <;> omega
  have y : ∀ x, S B.ids.ls (fun i => (B.G x).inside (B.G i) A)-(B.G x).D A≤
      180+2*S B.ids.ls (big x) := by
    intro x;have r := mono B.ids.ls _ _ (fun j _ => t x j)
    rw [add,add,constant,scale,right,deltaOne] at r;unfold k at e;omega
  have m := mono B.ids.ls _ _ (fun x _ => y x)
  rw [← B.repeatedSum,add,constant,scale] at m
  have z := B.floorRepeats h n s a e
  unfold k at e;unfold big at m;omega
#print axioms heavyPairs
end Batch
def Flat (p : Boundary V W) : Prop :=
  ∀ (u v : V) (w : W), meet p u v=1 → p.C u w=1 → p.C v w=1 →
    ∀ i j, p.C i w=0 → p.C j w=0 →
    grid p u v i=1 → grid p u v j=1 → 1≤meet p i j
omit h in
theorem swappedHit (i j v : V) (r : K v i=1) (t : K v j=1) : grid p i j v=1 := by
  unfold grid;rw [meetSym i v,meetSym j v,r,t];decide
theorem offHit (v i j : V) (l : grid p i j v=1) :
    K v i=1 ∧ K v j=1 := by
  unfold grid at l;rw [meetSym i v,meetSym j v] at l
  rcases casesK h v i with ⟨_,a⟩|⟨_,a|a⟩ <;>
    rcases casesK h v j with ⟨_,b⟩|⟨_,b|b⟩ <;> rw [a,b] at l ⊢ <;> omega
theorem flatExact (n : p.lines.ls.length=2850) (f : Flat p) : Pair.Exact p := by
  intro i j d
  have l : ∀ w, defect p i j w≤0 := by
    intro w;rcases p.binary i w with a|a
    case inr => rw [endpoint h n i j d w a];omega
    rcases p.binary j w with b|b
    case inr => rw [defectSwap,endpoint h n j i (by rw [meetSym j i,d]) w b];omega
    apply Classical.byContradiction;intro t;unfold defect hits at t
    rw [a,b] at t
    have r : ∀ v, grid p i j v*p.C v w=0 ∨ grid p i j v*p.C v w=1 := by
      intro v;rcases gridBit h _ _ d v with x|x <;> rcases p.binary v w with y|y <;> simp [x,y]
    obtain ⟨u,v,k,x,y⟩ := two p.lines _ r (by omega)
    have check : ∀ z, grid p i j z*p.C z w=1 → K z i=1 ∧ K z j=1 ∧ p.C z w=1 := by
      intro z q;rcases p.binary z w with t|t
      · simp [t] at q
      rw [t,Int.mul_one] at q;obtain ⟨e,g⟩ := offHit h _ _ _ q;exact ⟨e,g,t⟩
    obtain ⟨r₁,r₂,r₃⟩ := check u x
    obtain ⟨s₁,s₂,s₃⟩ := check v y
    have e : K u v=1 := by rw [touch h u w r₃ v s₃,show eqI u v=0 from if_neg k];decide
    have := f u v w e r₃ s₃ i j a b (by unfold grid;rw [r₁,s₁];decide)
      (by unfold grid;rw [r₂,s₂];decide)
    omega
  have t := extSum p.points (defect p i j) (fun _ => 0) l
    (by rw [defectZero h n i j d,constant,Int.mul_zero])
  exact fun w => congrFun t w
theorem exactFlat (s : Pair.Exact p) : Flat p := by
  intro u v w r x y i j a b l k
  have n : u≠v := by intro t;subst v;rw [onDiag h] at r;contradiction
  by_cases d : K i j=0
  · have t := s i j d w;unfold defect at t;rw [a,b] at t
    obtain ⟨l₁,l₂⟩ := offHit h _ _ _ l
    obtain ⟨k₁,k₂⟩ := offHit h _ _ _ k
    have z := atLeastTwo p.lines (fun q => grid p i j q*p.C q w)
      (by intro q;dsimp only;have := gridBit h _ _ d q
          rcases p.binary q w with e|e <;> rw [e] <;> omega)
      u v n (by dsimp only;rw [x,Int.mul_one];unfold grid;rw [l₁,k₁];decide)
      (by dsimp only;rw [y,Int.mul_one];unfold grid;rw [l₂,k₂];decide)
    change 2≤hits p i j w at z;omega
  have := meetPos (p:=p) i j;omega
theorem geometry (n : p.lines.ls.length=2850) : Flat p ↔ Pair.Exact p :=
  ⟨flatExact h n,exactFlat h⟩
theorem packing {I : Type} (B : Batch p I) (n : p.lines.ls.length=2850)
    (f : Flat p) (a : B.Dense A) : B.ids.ls.length≤11 :=
  B.eleven h n ((geometry h n).mp f) a
#print axioms geometry
#print axioms packing
end Grid
end
end Residue
