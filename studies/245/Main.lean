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
def Dense (A : Matrix V) : Prop := 170≤g.count A+A g.u g.z
def totalWaste (A : Matrix V) := S p.lines.ls (g.waste A)
theorem rich (n : p.lines.ls.length=2850) (b : g.Dense A) :
    g.totalWaste A≤26 ∧ 2616≤8*g.D A-4*g.totalWaste A := by
  have y : g.D A=2*g.count A := twice h _ _
  have := g.upper h n;have := h.bitA g.u g.z;unfold Dense at b
  unfold totalWaste;omega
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
def P := spreadCost p g.u g.z
def N := S p.lines.ls (g.overlap f)
def err := defect p g.u g.z
def fee (w : W) := g.err w*(g.err w+1)
def billZ (z : V) := S p.points.ls (fun w => g.fee w*p.C z w)
def shift (z : V) := S p.points.ls (fun w => g.err w*p.C z w)
omit h in
theorem feePos (w : W) : 0≤g.fee w := by
  have t := consecutive (g.err w+1);unfold fee
  rw [Int.add_sub_cancel,Int.mul_comm] at t;exact t
theorem fees (n : p.lines.ls.length=2850) : S p.points.ls g.fee=g.P := by
  unfold fee err;simp only [Int.mul_add,Int.mul_one,add,defectZero h n _ _ g.disj,Int.add_zero];rfl
theorem allowance (n : p.lines.ls.length=2850) (x : g.Dense A) :
    g.P+g.totalWaste A≤26 ∧ g.P≤26 ∧ 2616+4*g.P≤8*g.D A-4*g.totalWaste A := by
  have := g.budget h n;have := h.bitA g.u g.z
  have y : g.D A=2*g.count A := twice h _ _
  have := nn L _ (fun i _ => g.minor h i)
  unfold P totalWaste;unfold Dense at x;omega
theorem shiftFormula (a : g.u=f.u) :
    g.N f=8+7*K g.z f.z+g.shift f.z := by
  have d : K g.u f.z=0 := by rw [a,f.disj]
  unfold N;rw [funext (g.overlapWeight h f a),g.hitsColumn]
  unfold shift err defect;unfold meet at d ⊢
  simp only [Int.sub_mul,Int.one_mul,Int.mul_assoc,sub,scale,weight8 h,d];omega
omit h in
theorem billFloor (z : V) : 0≤g.billZ z ∧ 2*g.shift z≤g.billZ z := by
  have t : ∀ w, 2*(g.err w*p.C z w)≤g.fee w*p.C z w := by
    intro w;rcases p.binary z w with a|a
    · simp [a]
    have := consecutive (g.err w);unfold fee
    simp only [a,Int.mul_one,Int.mul_sub,Int.mul_add] at *;omega
  have y := mono p.points.ls _ _ (fun w _ => t w);rw [scale] at y
  exact ⟨nn _ _ (fun w _ => Int.mul_nonneg (g.feePos w) (by have := p.binary z w;omega)),y⟩
theorem billFour (z : V) : 4*g.shift z-16≤g.billZ z := by
  have t : ∀ w, 4*(g.err w*p.C z w)-2*p.C z w≤g.fee w*p.C z w := by
    intro w;rcases p.binary z w with a|a
    · simp [a]
    have e := consecutive (g.err w-1);unfold fee
    simp only [a,Int.mul_one,Int.mul_sub,Int.mul_add,Int.sub_mul,Int.one_mul] at e ⊢;omega
  have y := mono p.points.ls _ _ (fun w _ => t w)
  rw [sub,scale,scale,weight8 h] at y;exact y
theorem billLimit (n : p.lines.ls.length=2850) (z : V) : g.billZ z≤g.P := by
  rw [← g.fees h n];apply mono;intro w _
  have := g.feePos w;rcases p.binary z w with a|a <;> rw [a] <;> omega
theorem lowerShift (n : p.lines.ls.length=2850) (z : V) : -2*g.shift z≤g.P := by
  have t : ∀ w, -2*(g.err w*p.C z w)≤g.err w*(g.err w-1) := by
    intro w;rcases p.binary z w with a|a
    · have := consecutive (g.err w);rw [a];omega
    have := g.feePos w;unfold fee at this;rw [a,Int.mul_one,Int.mul_sub,Int.mul_one]
    rw [Int.mul_add,Int.mul_one] at this;omega
  have r := mono p.points.ls _ _ (fun w _ => t w)
  rw [scale] at r;unfold shift P spreadCost err at *
  simp only [Int.mul_sub,Int.mul_one,sub,defectZero h n _ _ g.disj] at r;omega
theorem apart (n : p.lines.ls.length=2850) (b : Separated p A) (a : g.u=f.u)
    (d : g.z≠f.z) (x : g.Dense A) (y : f.Dense A) : K g.z f.z=0 := by
  rcases casesK h g.z f.z with ⟨u,_⟩|⟨_,r|r⟩
  · contradiction
  · exact r
  obtain ⟨w,l,k⟩ := common _ _ r
  have e := g.shiftFormula h f a;unfold N at e
  have := g.starEight h f n a w l k;have := g.starDegree h f w
  have := g.splitInside h f b d w l k;have := g.mutualCost h f a
  have := g.allowance h n x;have := f.rich h n y;have := g.lowerShift h n f.z;omega
#print axioms apart
def H (w : W) := S p.lines.ls (fun i => g.overlap f i*p.C i w)
def mass := S p.points.ls (fun w => g.H f w*g.H f w)
def triple (w : W) := p.C g.u w+p.C g.z w+p.C f.z w
theorem sumH : S p.points.ls (g.H f)=8*g.N f := by
  unfold H N;rw [swap];simp only [scale,weight8 h,right,Int.mul_comm _ 8]
theorem sumThree : S p.points.ls (g.triple f)=24 := by
  unfold triple;rw [add,add,weight8 h,weight8 h,weight8 h];decide
omit h in
theorem threeBit (a : g.u=f.u) (d : K g.z f.z=0) (w : W) :
    g.triple f w=0 ∨ g.triple f w=1 := by
  have e : ∀ i j, K i j=0 → p.C i w+p.C j w≤1 := by
    intro i j r;rcases p.binary i w with l|l <;> rcases p.binary j w with k|k
      <;> first | omega | have := incidence i w l j k;omega
  have := e _ _ g.disj;have := e _ _ f.disj;have := e _ _ d
  have := p.binary g.u w;have := p.binary g.z w;have := p.binary f.z w
  unfold triple;simp only [← a] at *;omega
omit h in
theorem incidenceSum (v : V) :
    S p.points.ls (fun w => g.H f w*p.C v w)=
    S L (fun i => g.overlap f i*K v i) := by
  unfold H meet;simp only [← right,← scale];rw [swap];congr 1;funext i;congr 1;funext w;ac_rfl
theorem onThree : S p.points.ls (fun w => g.H f w*g.triple f w)=3*g.N f := by
  unfold triple;simp only [Int.mul_add,add,incidenceSum];rw [← add,← add]
  have z : ∀ i, g.overlap f i*K g.u i+g.overlap f i*K g.z i+g.overlap f i*K f.z i=3*g.overlap f i := by
    intro i;rcases g.overlapBit h f i with t|t
    · simp [t]
    obtain ⟨x,y⟩ := g.both h f i t
    rw [(g.marked h i x).1,(g.marked h i x).2,(f.marked h i y).2,t];decide
  simp only [z,scale];rfl
theorem collision (a : g.u=f.u) (d : K g.z f.z=0) (c : Int) :
    8*g.N f+2*c*(3*g.N f)-c*(c+1)*24≤g.mass f := by
  have z : ∀ w, g.H f w+2*c*(g.H f w*g.triple f w)-c*(c+1)*g.triple f w≤
      g.H f w*g.H f w := by
    intro w
    rcases g.threeBit f a d w with t|t
    · have := consecutive (g.H f w);rw [Int.mul_sub,Int.mul_one] at this;rw [t];omega
    have y := consecutive (g.H f w-c)
    rw [t,Int.mul_one,Int.mul_one]
    simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.mul_one,Int.mul_assoc,
      Int.mul_comm (g.H f w) c] at y ⊢;omega
  have y := mono p.points.ls _ _ (fun w _ => z w)
  rw [sub,add,scale,scale,g.sumH h f,g.sumThree h f,g.onThree h f] at y;exact y
omit h in
theorem gramO :
    S L (fun i => g.overlap f i*S L (fun j => K i j*g.overlap f j))=g.mass f := by
  have e : ∀ i, S L (fun j => K i j*g.overlap f j)=
      S p.points.ls (fun w => p.C i w*g.H f w) := by
    intro i;unfold meet H;simp only [← right,← scale];rw [swap]
    congr 1;funext w;congr 1;funext j;ac_rfl
  unfold mass;simp only [e,← scale];rw [swap];congr 1;funext w
  simp only [← Int.mul_assoc,right];rfl
theorem degreeSquares :
    S L (fun i => g.commonDeg f A i*g.commonDeg f A i)=
      56*g.N f+g.N f*g.N f-g.inside f A-g.mass f := by
  have t := g.gramO f
  have r : ∀ i, g.overlap f i*S L (fun j => K i j*g.overlap f j)=
      56*g.overlap f i+g.overlap f i*g.N f-g.overlap f i*g.commonDeg f A i-
        g.overlap f i*applyA p A (g.commonDeg f A) i := by
    intro i;rw [application h]
    change g.overlap f i*(56*g.overlap f i+g.N f-g.commonDeg f A i-
        applyA p A (g.commonDeg f A) i)=_
    rcases g.overlapBit h f i with b|b <;> simp [b]
  have e : S L (fun i => g.commonDeg f A i*g.commonDeg f A i)=
      S L (fun i => g.overlap f i*applyA p A (g.commonDeg f A) i) :=
    adjoint h.sym (g.overlap f) (g.commonDeg f A)
  simp only [r,sub,add,scale,right,← e] at t
  unfold N inside at *;omega
theorem degreeTotal : S L (g.commonDeg f A)=49*g.N f := by
  have t := adjoint (p:=p) h.sym (g.overlap f) (fun _ => 1)
  unfold applyA at t;simp only [Int.mul_one,h.regular,right] at t
  rw [Int.mul_comm _ 49] at t;exact t
theorem localSquare (i : V) (c : Int) :
    g.commonDeg f A i+(2*c)*(g.overlap f i*g.commonDeg f A i)-c*(c+1)*g.overlap f i≤
      g.commonDeg f A i*g.commonDeg f A i := by
  rcases g.overlapBit h f i with t|t
  · have := consecutive (g.commonDeg f A i);rw [Int.mul_sub,Int.mul_one] at this;rw [t];omega
  have z := consecutive (g.commonDeg f A i-c)
  rw [t,Int.one_mul,Int.mul_one]
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.mul_one,Int.mul_assoc,
    Int.mul_comm (g.commonDeg f A i) c] at z ⊢;omega
theorem localMoment (c : Int) :
    (2*c+1)*g.inside f A≤g.N f*g.N f+(7+c*(c+1))*g.N f-g.mass f := by
  have t := mono L _ _ (fun i _ => g.localSquare h f i c)
  rw [sub,add,scale,scale,g.degreeTotal h f,g.degreeSquares h f] at t
  rw [Int.add_mul,Int.one_mul,Int.add_mul];unfold N inside at *;omega
omit h in
theorem overlapCert (l d r y : Int) (a : 0≤l)
    (b : 0≤y) (c : 2*(l-8)≤y) (x : 4*(l-8)-16≤y) (u : y≤26)
    (i : 8*l≤r) (j : 14*l-48≤r) (k : 20*l-144≤r)
    (s : 5*d≤l*l+13*l-r) (t : 7*d≤l*l+19*l-r) :
    4*d-9*l≤8+4*y := by
  have z : l=0 ∨ l=1 ∨ l=2 ∨ l=3 ∨ l=4 ∨ l=5 ∨ l=6 ∨ l=7 ∨ l=8 ∨
      l=9 ∨ l=10 ∨ l=11 ∨ l=12 ∨ l=13 ∨ l=14 ∨ l=15 ∨ l=16 ∨ l=17 ∨ l=18 := by omega
  rcases z with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z <;> subst l <;> omega
theorem pairLimit (n : p.lines.ls.length=2850) (a : g.u=f.u) (d : K g.z f.z=0) (x : g.Dense A) :
    4*g.inside f A-9*g.N f≤8+4*g.billZ f.z := by
  have y := g.shiftFormula h f a;rw [d] at y
  have := g.billFloor f.z;have := g.billFour h f.z;have := g.billLimit h n f.z
  have := g.allowance h n x
  have := g.collision h f a d 0;have := g.collision h f a d 1;have := g.collision h f a d 2
  apply overlapCert _ _ (g.mass f) _
  · exact nn L _ (fun i _ => by have := g.overlapBit h f i;omega)
  all_goals first | exact g.localMoment h f 2 | exact g.localMoment h f 3 | omega
#print axioms pairLimit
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
def Disjoint := ∀ x y, x≠y → K (B.G x).z (B.G y).z=0
def P := S B.ids.ls (fun x => (B.G x).P)
def T := S L (fun i => B.t i*(B.t i-1))
variable (n : p.lines.ls.length=2850) (s : B.Disjoint) (a : B.Dense A)
include n s a
omit n a h in
theorem pointBound (w : W) :
    S B.ids.ls (fun x => p.C (B.G x).z w)≤1-p.C B.u w := by
  rcases p.binary B.u w with b|b
  · rw [b];apply Classical.byContradiction;intro t
    obtain ⟨x,y,l,u,v⟩ := two B.ids _ (fun x => p.binary (B.G x).z w) (by omega)
    have := incidence _ w u _ v;have := s x y l;omega
  have r : ∀ x, p.C (B.G x).z w=0 := by
    intro x;rcases p.binary (B.G x).z w with c|c
    · exact c
    have := incidence _ w b _ c;have d := (B.G x).disj;rw [B.same] at d;omega
  simp only [r,constant,Int.mul_zero,b];omega
omit a in
theorem axisBound : B.k≤49 := by
  have t := mono p.points.ls _ _ (fun w _ => B.pointBound s w)
  rw [swap,sub,constant,sizePoints h n,weight8 h] at t
  simp only [weight8 h,constant] at t;unfold k;omega
omit n a in
theorem multiplicity (i : V) (z : K B.u i=1) : B.t i≤7 := by
  have e : ∀ x, (B.G x).mark i=K (B.G x).z i := by
    intro x;unfold Pair.mark grid;rw [B.same,z,Int.one_mul]
  have t := mono p.points.ls (fun w => S B.ids.ls (fun x => p.C (B.G x).z w)*p.C i w)
      (fun w => (1-p.C B.u w)*p.C i w) (by
    intro w _;exact Int.mul_le_mul_of_nonneg_right (B.pointBound s w)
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
theorem score : 2616*B.k+4*B.P≤8*S L (B.d A)-4*S L (B.w A) := by
  have t : ∀ x, 2616+4*(B.G x).P≤8*(B.G x).D A-4*S L (fun i => (B.G x).mark i*(B.G x).waste A i) := by
    intro x
    have y := ((B.G x).allowance h n (a x)).2.2
    have e := mono L (fun i => (B.G x).mark i*(B.G x).waste A i) ((B.G x).waste A)
      (by intro i _;dsimp only;have := (B.G x).minor h i
          rcases (B.G x).bit h i with b|b <;> rw [b] <;> omega)
    unfold Pair.totalWaste at y;omega
  have z := mono B.ids.ls _ _ (fun x _ => t x)
  rw [add,scale,constant,sub,scale,scale,Int.mul_comm _ 2616] at z
  unfold k P d w;rw [swap,swap L B.ids.ls];simp only [Pair.bm];exact z
omit h n a s in
theorem expandT (i : V) : B.t i*B.t i=
    S B.ids.ls (fun x => S B.ids.ls (fun y => (B.G x).overlap (B.G y) i)) := by
  unfold t Pair.overlap;rw [← right];simp only [scale]
omit s a in
omit n in
theorem selfOverlap (x : I) : (B.G x).overlap (B.G x)=(B.G x).mark := by
  funext i;unfold Pair.overlap;rcases (B.G x).bit h i with z|z <;> simp [z]
omit s a in
theorem vertexPairs : B.T=S B.ids.ls (fun x => S B.ids.ls (fun y =>
    (B.G x).N (B.G y))-64) := by
  have e : ∀ x, S L (fun i => S B.ids.ls (fun y => (B.G x).overlap (B.G y) i))=
      S B.ids.ls (fun y => (B.G x).N (B.G y)) := by intro x;rw [swap];rfl
  unfold T;simp only [Int.mul_sub,Int.mul_one,sub,B.total h n,B.expandT]
  rw [swap];simp only [e,constant];unfold k;rw [Int.mul_comm _ 64]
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
omit n a in
theorem estimate (i : V) :
    8*B.d A i+9*(B.t i*(B.t i-1))≤
    4*B.w A i+4*B.repeated A i+21*tangent p B.u i+27*B.t i := by
  by_cases y : K B.u i=1
  · have e := (Pair.exclusion h _ _ y).1
    rw [show tangent p B.u i=1 by simp [tangent,eqI,e,y],Int.mul_one]
    exact certificate _ _ _ _ (B.nonneg h i) (B.multiplicity h s i y)
      (B.linearCost h i) (B.linearRep h i y)
  have z : tangent p B.u i=0 := by
    unfold tangent;rcases casesK h B.u i with ⟨u,v⟩|⟨u,v|v⟩
    · rw [v,show eqI B.u i=1 from if_pos u];decide
    · rw [v,show eqI B.u i=0 from if_neg u];decide
    · contradiction
  unfold d t w repeated r;simp [B.out h i y,constant,z]
omit a in
theorem fees (x : I) : S B.ids.ls (fun y => (B.G x).billZ (B.G y).z)≤(B.G x).P := by
  rw [← (B.G x).fees h n]
  unfold Pair.billZ;rw [swap]
  apply mono;intro w _;dsimp only;rw [scale]
  have y := B.pointBound s w
  have t : S B.ids.ls (fun i => p.C (B.G i).z w)≤1 := by have := p.binary B.u w;omega
  have z := Int.mul_le_mul_of_nonneg_left t ((B.G x).feePos w)
  rw [Int.mul_one] at z;exact z
theorem pairRow (x : I) :
    4*(S B.ids.ls (fun y => (B.G x).inside (B.G y) A)-(B.G x).D A)-
    9*(S B.ids.ls (fun y => (B.G x).N (B.G y))-64)≤8*(B.k-1)+4*(B.G x).P := by
  have r : ∀ y, 4*(B.G x).inside (B.G y) A-9*(B.G x).N (B.G y)≤
      8+4*(B.G x).billZ (B.G y).z+eqI x y*(4*(B.G x).D A-9*64-8) := by
    intro y;by_cases e : x=y
    · subst y;rw [B.diagonal h,show eqI x x=1 from if_pos rfl]
      have t : (B.G x).N (B.G x)=64 := by unfold Pair.N;rw [B.selfOverlap h,(B.G x).total h n]
      have := ((B.G x).billFloor (B.G x).z).1;omega
    · rw [show eqI x y=0 from if_neg e,Int.zero_mul,Int.add_zero]
      exact (B.G x).pairLimit h (B.G y) n (by rw [B.same,B.same]) (s x y e) (a x)
  have t := mono B.ids.ls _ _ (fun y _ => r y)
  rw [sub,scale,scale,add,add,constant,scale,right,deltaOne] at t
  have z := B.fees h n s x;unfold k;omega
theorem pairBound :
    4*S L (B.repeated A)-9*B.T≤8*(B.k*(B.k-1))+4*B.P := by
  have t := mono B.ids.ls _ _ (fun x _ => B.pairRow h n s a x)
  rw [sub,scale,scale,add,constant,scale,← B.repeatedSum,← B.vertexPairs h n,
    Int.mul_left_comm _ 8] at t;exact t
theorem quadratic :
    8*(B.k*(B.k-1))-888*B.k+9408≥0 := by
  have t := mono L _ _ (fun i _ => B.estimate h s i)
  simp only [add,scale,B.total h n,(sizes h n B.u).1] at t
  have z := B.pairBound h n s a;unfold T at z
  have := B.score h n a;omega
theorem eleven : B.ids.ls.length≤11 := by
  have u := B.axisBound h n s
  have t := B.quadratic h n s a
  apply Classical.byContradiction;intro x
  have l : 12≤B.k := by unfold k;omega
  have z := Int.mul_nonneg (show 0≤B.k-12 by omega) (show 0≤49-B.k by omega)
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub] at z
  rw [Int.mul_sub B.k,Int.mul_one] at t
  rw [Int.mul_comm B.k 49] at z;omega
omit s in
theorem automatic (b : Pair.Separated p A) : B.Disjoint :=
  fun x y l => (B.G x).apart h (B.G y) n b (by rw [B.same,B.same])
    (B.different x y l) (a x) (a y)
omit s in
theorem relaxed (b : Pair.Separated p A) : B.ids.ls.length≤11 :=
  B.eleven h n (B.automatic h n a b) a
#print axioms fees
#print axioms pairBound
#print axioms eleven
#print axioms relaxed
end Batch
def bad (p : Boundary V W) (A : Matrix V) (i j : V) : Int :=
  if A i j=1 ∧ ∃ w, defect p i j w≠0 then 1 else 0
def faults (p : Boundary V W) (A : Matrix V) := S p.lines.ls (fun i => S p.lines.ls (bad p A i))
omit h in
theorem badNonneg (i j : V) : 0≤bad p A i j := by unfold bad;split <;> decide
theorem evenFaults : ∃ k, faults p A=2*k := by
  apply parity
  · intro i j;unfold bad;rw [h.sym i j]
    rw [show defect p i j=defect p j i from funext (defectSwap i j)]
  · intro i;simp [bad,h.zero]
namespace Pair
variable (g f : Pair p)
theorem exposed (l : g.z≠f.z) (w : W) (x : p.C g.z w=1) (y : p.C f.z w=1)
    (i j : V) (r : A i j=1) (a : g.overlap f i=1) (b : g.overlap f j=1)
    (d : p.C i w=0) (e : p.C j w=0) : bad p A i j=1 := by
  obtain ⟨i₁,i₂⟩ := g.both h f i a
  obtain ⟨j₁,j₂⟩ := g.both h f j b
  have t : grid p i j g.z=1 := by
    unfold grid;rw [meetSym i g.z,meetSym j g.z,(g.marked h i i₁).2,(g.marked h j j₁).2];decide
  have u : grid p i j f.z=1 := by
    unfold grid;rw [meetSym i f.z,meetSym j f.z,(f.marked h i i₂).2,(f.marked h j j₂).2];decide
  have z := atLeastTwo p.lines (fun q => grid p i j q*p.C q w)
    (by intro q;dsimp only;have := gridBit h i j (skewEdge h _ _ r) q
        rcases p.binary q w with s|s <;> rw [s] <;> omega)
    g.z f.z l (by dsimp only;rw [t,x];decide) (by dsimp only;rw [u,y];decide)
  change 2≤hits p i j w at z
  exact if_pos ⟨r,w,by unfold defect;rw [d,e];omega⟩
theorem charge (l : g.z≠f.z) (w : W) (x : p.C g.z w=1) (y : p.C f.z w=1) :
    g.inside f A≤2*S L (fun i => g.star f w i*g.commonDeg f A i)+faults p A := by
  have a : ∀ i j, g.overlap f i*(A i j*g.overlap f j)≤
      g.star f w i*(A i j*g.overlap f j)+g.overlap f i*(A i j*g.star f w j)+bad p A i j := by
    intro i j;have := badNonneg (p:=p) (A:=A) i j
    unfold star
    rcases h.bitA i j with r|r
    · simp [r,this]
    rcases g.overlapBit h f i with t|t
    · simp [t,this]
    rcases g.overlapBit h f j with k|k
    · simp [k,this]
    rw [t,r,k]
    rcases p.binary i w with m|m <;> rcases p.binary j w with q|q
      <;> first | omega | have := g.exposed h f l w x y i j r t k m q;omega
  have z : ∀ i, g.overlap f i*g.commonDeg f A i≤
      g.star f w i*g.commonDeg f A i+g.overlap f i*applyA p A (g.star f w) i+S L (bad p A i) := by
    intro i;have v := mono L _ _ (fun j _ => a i j);rw [add,add,scale,scale,scale] at v;exact v
  have b : S L (fun i => g.overlap f i*applyA p A (g.star f w) i)=
      S L (fun i => g.star f w i*g.commonDeg f A i) := by
    rw [← adjoint h.sym];unfold commonDeg;congr 1;funext i;rw [Int.mul_comm]
  have t := mono L _ _ (fun i _ => z i)
  rw [add,add,b] at t;unfold inside faults;omega
theorem crash (n : p.lines.ls.length=2850) (a : g.u=f.u)
    (d : K g.z f.z=1) (x : g.Dense A) (y : f.Dense A) : 6≤faults p A := by
  have l : g.z≠f.z := by intro r;rw [r,onDiag h] at d;contradiction
  obtain ⟨w,q,r⟩ := common _ _ d
  have e := g.shiftFormula h f a;unfold N at e
  have := g.starEight h f n a w q r;have := g.starDegree h f w
  have := g.charge h f l w q r;have := g.mutualCost h f a
  have := g.allowance h n x;have := f.rich h n y;have := g.lowerShift h n f.z
  obtain ⟨k,c⟩ := evenFaults h;omega
end Pair
namespace Flux
variable (w : W)
theorem meanHits (n : p.lines.ls.length=2850) (i : V) :
    S L (fun j => A i j*hits p i j w)=56+336*p.C i w := by
  have e : ∀ v, S L (fun j => A i j*(grid p i j v*p.C v w))=
      7*(K i v*p.C v w)-56*(eqI i v*p.C v w) := by
    intro v
    have z : ∀ j, A i j*(grid p i j v*p.C v w)=
        K i v*(A i j*K v j)*p.C v w := by
      intro j;unfold grid;rw [meetSym j v];ac_rfl
    simp only [z,right,scale,rowQ h,meetSym v i]
    rcases casesK h i v with ⟨a,b⟩|⟨a,b|b⟩
    · rw [b,show eqI i v=1 from if_pos a];omega
    · rw [b,show eqI i v=0 from if_neg a];omega
    · rw [b,show eqI i v=0 from if_neg a];omega
  unfold hits;simp only [← scale];rw [swap]
  simp only [e,sub,scale,delta,pencil h n];omega
def flow (p : Boundary V W) (A : Matrix V) (w : W) (i j : V) := A i j*defect p i j w
theorem balanced (n : p.lines.ls.length=2850) (i : V) : S L (flow p A w i)=0 := by
  have t : ∀ j, flow p A w i j=A i j*hits p i j w-A i j-
      7*(A i j*p.C i w)-7*(A i j*p.C j w) := by
    intro j;unfold flow defect;rw [Int.mul_sub,Int.mul_sub,Int.mul_sub,Int.mul_one,
      Int.mul_left_comm _ 7,Int.mul_left_comm _ 7]
  rw [funext t,sub,sub,sub,meanHits h w n,scale,scale,right,h.regular]
  have := h.spread i w;omega
theorem lower (n : p.lines.ls.length=2850) (i j : V) : -1≤flow p A w i j := by
  unfold flow
  rcases h.bitA i j with a|a
  · rw [a,Int.zero_mul];decide
  rw [a,Int.one_mul]
  have d := skewEdge h i j a
  rcases p.binary i w with b|b
  case inr => rw [endpoint h n i j d w b];decide
  rcases p.binary j w with c|c
  case inr => rw [defectSwap,endpoint h n j i (by rw [meetSym j i];exact d) w c];decide
  have t : 0≤hits p i j w := by
    apply nn;intro v _;rcases gridBit h i j d v with x|x <;>
      rcases p.binary v w with y|y <;> rw [x,y] <;> decide
  unfold defect;rw [b,c];omega
theorem sym (i j : V) : flow p A w i j=flow p A w j i := by
  unfold flow;rw [h.sym i j,defectSwap i j]
theorem link (i j : V) (r : flow p A w i j≠0) : A i j=1 ∧ bad p A i j=1 := by
  unfold flow at r
  have t := (h.bitA i j).resolve_left (by intro z;simp [z] at r)
  exact ⟨t,if_pos ⟨t,w,by rw [t,Int.one_mul] at r;exact r⟩⟩
#print axioms balanced
end Flux
namespace Flux
def Z (Y : V → Int) (i : V) := 1-Y i
def one (_ : V) : Int := 1
def Q (p : Boundary V W) (Y : V → Int) (M : Matrix V) (X : V → Int) :=
  S p.lines.ls (fun i => S p.lines.ls (fun j => Y i*(M i j*X j)))
def Binary (Y : V → Int) := ∀ i, Y i=0 ∨ Y i=1
def Sym (M : Matrix V) := ∀ i j, M i j=M j i
omit h in
theorem transpose {M : Matrix V} (s : Sym M) (X Y : V → Int) :
    Q p X M Y=Q p Y M X := by
  unfold Q;rw [swap];congr 1;funext i;congr 1;funext j;rw [s j i];ac_rfl
omit h in
theorem splitQ (M : Matrix V) (X Y : V → Int) :
    Q p X M Y+Q p X M (Z Y)=Q p X M one := by
  unfold Q Z one;simp only [Int.mul_sub,Int.mul_one,sub];omega
omit h in
theorem addQ (M : Matrix V) (X Y T : V → Int) :
    Q p X M (fun i => Y i+T i)=Q p X M Y+Q p X M T := by
  unfold Q;simp only [Int.mul_add,add]
omit h in
theorem subQ (X Y : V → Int) (B C : Matrix V) :
    Q p X (fun i j => B i j-C i j) Y=Q p X B Y-Q p X C Y := by
  unfold Q;simp only [Int.sub_mul,Int.mul_sub,sub]
omit h in
theorem nonneg {X Y : V → Int} {M : Matrix V} (a : Binary X) (b : Binary Y)
    (m : ∀ i j, 0≤M i j) : 0≤Q p X M Y := by
  apply nn;intro i _;apply nn;intro j _
  exact Int.mul_nonneg (by have := a i;omega)
    (Int.mul_nonneg (m i j) (by have := b j;omega))
omit h in
theorem opposite {Y : V → Int} (b : Binary Y) : Binary (Z Y) := by
  intro i;unfold Z;have := b i;omega
omit h in
theorem four {M : Matrix V} (s : Sym M) (Y : V → Int) :
    Q p one M one=Q p Y M Y+2*Q p Y M (Z Y)+Q p (Z Y) M (Z Y) := by
  have a := splitQ (p:=p) M Y Y
  have b := splitQ (p:=p) M (Z Y) Y
  have c := splitQ (p:=p) M one Y
  rw [transpose s (Z Y) Y] at b
  rw [transpose s one Y,transpose s one (Z Y)] at c;omega
omit h in
theorem byRow (X : V → Int) (M : Matrix V) : Q p X M one=S L (fun i => X i*S L (M i)) := by
  unfold Q one;simp only [Int.mul_one,scale]
variable (w : W)
local notation "F" => flow p A w
def pos (p : Boundary V W) (A : Matrix V) (w : W) (i j : V) :=
  if flow p A w i j>0 then flow p A w i j else 0
def neg (p : Boundary V W) (A : Matrix V) (w : W) (i j : V) :=
  if flow p A w i j<0 then (1:Int) else 0
def flag (p : Boundary V W) (A : Matrix V) (w : W) (i j : V) :=
  if flow p A w i j>0 then (1:Int) else 0
local notation "D" => pos p A w
local notation "R" => neg p A w
local notation "H" => flag p A w
theorem posSym : Sym D := by intro i j;unfold pos;rw [sym h w i j]
theorem negSym : Sym R := by intro i j;unfold neg;rw [sym h w i j]
theorem flagSym : Sym H := by intro i j;unfold flag;rw [sym h w i j]
omit h in
theorem posNN (i j : V) : 0≤D i j := by unfold pos;split <;> omega
omit h in
theorem flagNN (i j : V) : 0≤H i j := by unfold flag;split <;> omega
omit h in
theorem negNN (i j : V) : 0≤R i j := by unfold neg;split <;> omega
theorem lively (i j : V) : H i j+R i j≤bad p A i j := by
  by_cases d : F i j=0
  · have := badNonneg (p:=p) (A:=A) i j;unfold flag neg;rw [d];simp [this]
  rw [(link h w i j d).2];unfold flag neg;split <;> split <;> omega
theorem liveTotal : Q p one H one+Q p one R one≤faults p A := by
  have t := mono L _ _ (fun i _ => mono L _ _ (fun j _ => lively h w i j))
  unfold Q one;simp only [Int.mul_one,Int.one_mul];simp only [add] at t;exact t
variable (n : p.lines.ls.length=2850)
include n
theorem rowFlow (i : V) : S L (D i)=S L (R i) := by
  have t : F i=(fun j => D i j-R i j) := by
    funext j;have := lower h w n i j;unfold pos neg;split <;> split <;> omega
  have a := balanced h w n i;rw [t,sub] at a;omega
theorem rowBlock (X : V → Int) : Q p X D one=Q p X R one := by
  rw [byRow,byRow];simp only [rowFlow h w n]
omit n in
theorem noShort (x y : V) (r : A x y=1) (j : V) (a : A x j=1) (b : A y j=1) : False := by
  have t := term L (fun i => A x i*A y i)
    (fun i _ => Int.mul_nonneg (by have := h.bitA x i;omega) (by have := h.bitA y i;omega))
    j (p.lines.all j)
  have d : x≠y := by intro u;subst y;rw [h.zero] at r;contradiction
  have z := h.path x y;change _+_+K x y=_ at z
  rw [show eqI x y=0 from if_neg d,skewEdge h x y r] at z;dsimp only at t;rw [a,b] at t;omega
omit n in
theorem noFour (x y i j : V) (r : A x y=1) (a : A x i=1) (b : A y j=1)
    (c : A i j=1) (d : y≠i) (e : x≠j) : False := by
  have t := atLeastTwo p.lines (fun k => A x k*A j k)
    (fun k => Int.mul_nonneg (by have := h.bitA x k;omega) (by have := h.bitA j k;omega))
    y i d (by dsimp only;rw [r,h.sym j y,b];decide) (by dsimp only;rw [a,h.sym j i,c];decide)
  have z := h.path x j;change _+_+K x j=_ at z
  rw [show eqI x j=0 from if_neg e] at z;have := meetPos (p:=p) x j;have := h.bitA x j;omega
def near (A : Matrix V) (x y i : V) := A x i + A y i
omit n in
theorem adjacentBinary (x y : V) (r : A x y=1) : Binary (near A x y) := by
  intro i;unfold near
  rcases h.bitA x i with l|l <;> rcases h.bitA y i with k|k <;> first | rw [l,k];decide | exact False.elim (noShort h x y r i l k)
omit n in
theorem noPair (x y : V) (r : A x y=1) (i j : V) (c : A i j=1)
    (e : i≠x) (f : i≠y) (g : j≠x) (k : j≠y) :
    near A x y i+near A x y j≤1 := by
  have a := adjacentBinary h x y r i;have b := adjacentBinary h x y r j
  have d := noShort h i j c x;rw [h.sym i x,h.sym j x] at d
  have z := noShort h i j c y;rw [h.sym i y,h.sym j y] at z
  have u : A x i=1 → A y j=1 → False :=
    fun m l => noFour h x y i j r m l c f.symm g.symm
  have v : A x j=1 → A y i=1 → False :=
    fun m l => noFour h x y j i r m l ((h.sym _ _).trans c) k.symm e.symm
  have := h.bitA x i;have := h.bitA y i;have := h.bitA x j;have := h.bitA y j
  unfold near at *
  rcases h.bitA x i with m|m <;> rcases h.bitA y i with l|l <;> rcases h.bitA x j with p₁|p₁ <;> rcases h.bitA y j with p₂|p₂ <;> first | omega | exact False.elim (d m p₁) | exact False.elim (z l p₂) | exact False.elim (u m p₂) | exact False.elim (v p₁ l)
variable (Y : V → Int) (b : Binary Y)
include b
def reach (Y : V → Int) (A : Matrix V) (x y i : V) := Y i*near A x y i
omit n in
theorem part (x y : V) (r : A x y=1) (i : V) : 0≤reach Y A x y i ∧ reach Y A x y i≤Y i := by
  unfold reach;rcases b i with t|t <;> rcases adjacentBinary h x y r i with u|u <;>
    rw [t,u] <;> decide
omit n in
theorem cover (x y : V) (r : A x y=1) (u : Y x=0) (v : Y y=0) (i j : V) :
    reach Y A x y i*(D i j*Y j)+Y i*(D i j*reach Y A x y j)≤Y i*(D i j*Y j) := by
  by_cases t : D i j=0
  · simp [t]
  have a := (link h w i j (by intro d;simp [pos,d] at t)).1
  rcases b i with e|e
  · simp [reach,e]
  rcases b j with f|f
  · simp [reach,f]
  have z := noPair h x y r i j a (by intro l;rw [l,u] at e;contradiction)
    (by intro l;rw [l,v] at e;contradiction) (by intro l;rw [l,u] at f;contradiction)
    (by intro l;rw [l,v] at f;contradiction)
  have := posNN (p:=p) (A:=A) w i j
  unfold reach;rcases adjacentBinary h x y r i with k|k <;>
    rcases adjacentBinary h x y r j with l|l <;> rw [e,f,k,l] <;> omega
omit n in
theorem independent (x y : V) (r : A x y=1) (u : Y x=0) (v : Y y=0) :
    2*Q p (reach Y A x y) D Y≤Q p Y D Y := by
  have z := mono L _ _ (fun i _ => mono L _ _ (fun j _ => cover h w Y b x y r u v i j))
  simp only [add] at z
  have q : Q p (reach Y A x y) D Y+Q p Y D (reach Y A x y)≤Q p Y D Y := z
  rw [transpose (posSym h w) Y (reach Y A x y)] at q;omega
omit n in
theorem crossUpper (x y : V) (r : A x y=1) :
    Q p (reach Y A x y) D (Z Y) ≤ Q p Y D (Z Y) := by
  unfold Q;apply mono;intro i _;apply mono;intro j _
  exact Int.mul_le_mul_of_nonneg_right (part h Y b x y r i).2
    (Int.mul_nonneg (posNN w i j) (by have := opposite b j;omega))
omit n in
theorem charged (x y : V) (r : A x y=1) (i : V) :
    Y i*(R x i+R y i)≤reach Y A x y i*S L (R i) := by
  have nnr : ∀ j ∈ L, 0≤R i j := fun j _ => negNN w i j
  have d : x≠y := by intro l;subst y;rw [h.zero] at r;contradiction
  have t : R i x+R i y≤S L (R i) := by
    have u := mono L (fun j => eqI x j*R i x+eqI y j*R i y) (R i) (by
      intro j _;dsimp only;by_cases a : x=j
      · subst j;simp [eqI,Ne.symm d]
      by_cases a' : y=j
      · subst j;simp [eqI,d]
      simp [eqI,a,a',negNN])
    rw [add,right,right,deltaOne,deltaOne] at u;omega
  rw [negSym h w i x,negSym h w i y] at t
  have e : ∀ j, A j i=0 → R j i=0 := by intro j k;simp [neg,flow,k]
  unfold reach;rcases b i with a|a
  · simp [a]
  rw [a,Int.one_mul,Int.one_mul]
  rcases adjacentBinary h x y r i with u|u
  · unfold near at u;have := h.bitA x i;have := h.bitA y i
    rw [e x (by omega),e y (by omega)];unfold near;rw [u];omega
  rw [u,Int.one_mul];exact t
omit n in
omit h in
theorem outsideRows {M : Matrix V} (pM : ∀ i j, 0≤M i j) (x y : V) (d : x≠y)
    (u : Y x=0) (v : Y y=0) :
    S L (fun j => M x j*Z Y j)+S L (fun j => M y j*Z Y j)≤Q p (Z Y) M (Z Y) := by
  let f := fun i => S L (fun j => M i j*Z Y j)
  have t := mono L (fun i => eqI x i*f x+eqI y i*f y) (fun i => Z Y i*f i) (by
    intro i _;dsimp only;by_cases e : x=i
    · subst i;simp [eqI,Ne.symm d,Z,u]
    by_cases r : y=i
    · subst i;simp [eqI,d,Z,v]
    simp only [eqI,if_neg e,if_neg r,Int.zero_mul,Int.zero_add]
    exact Int.mul_nonneg (by have := opposite b i;omega) (nn _ _ (fun j _ =>
      Int.mul_nonneg (pM _ _) (by have := opposite b j;omega))))
  rw [add,right,right,deltaOne,deltaOne,Int.one_mul,Int.one_mul] at t
  unfold Q;simp only [scale];exact t
theorem boundEdge (x y : V) (u : Y x=0) (v : Y y=0) (t : 0<D x y) :
    4*D x y ≤ Q p Y D Y+2*Q p Y D (Z Y)+2*Q p (Z Y) R (Z Y) ∧
      2≤Q p (Z Y) H (Z Y) := by
  have l : 0<F x y := by unfold pos at t;split at t <;> omega
  have r := (link h w x y (by omega)).1
  have d : x≠y := by intro e;subst y;rw [h.zero] at r;contradiction
  have k := outsideRows (p:=p) Y b (negNN (p:=p) (A:=A) w) x y d u v
  have a := mono L _ _ (fun i _ => charged h w Y b x y r i)
  rw [← byRow,← rowBlock h w n,← splitQ _ _ Y] at a
  have g := independent h w Y b x y r u v
  have j := crossUpper h w Y b x y r
  have m : ∀ i, S L (fun z => R i z*Z Y z)=S L (D i)-S L (fun z => Y z*R i z) := by
    intro i;unfold Z;simp only [Int.mul_sub,Int.mul_one,sub,Int.mul_comm (Y _) (R i _),rowFlow h w n]
  rw [m,m] at k
  simp only [Int.mul_add,add] at a
  have t₁ := term L (D x) (fun i _ => posNN w x i) y (p.lines.all y)
  have t₂ := term L (D y) (fun i _ => posNN w y i) x (p.lines.all x)
  rw [posSym h w y x] at t₂
  refine ⟨by omega,?_⟩
  have z := outsideRows (p:=p) Y b (flagNN (p:=p) (A:=A) w) x y d u v
  have aux : ∀ i j, Y j=0 → 0<F i j → 1≤S L (fun k => H i k*Z Y k) := by
    intro i j o e
    have s := term L (fun k => H i k*Z Y k) (fun k _ => Int.mul_nonneg
      (flagNN w i k) (by have := opposite b k;omega)) j (p.lines.all _)
    dsimp only at s;rw [show H i j=1 from if_pos e,show Z Y j=1 by simp [Z,o]] at s;exact s
  have := aux x y v l;have := aux y x u (by rw [sym h w y x];exact l);omega
omit h n in
theorem collapse (c : Int) (t : ∀ x y, Y x=0 → Y y=0 → 0<D x y → D x y≤c) :
    Q p (Z Y) D (Z Y) ≤ c*Q p (Z Y) H (Z Y) := by
  unfold Q;simp only [← scale]
  apply mono;intro i _;apply mono;intro j _;dsimp only
  rcases b i with i₀|i₀
  · rcases b j with j₀|j₀
    · simp only [Z,i₀,j₀,Int.sub_zero,Int.one_mul,Int.mul_one]
      by_cases l : F i j>0
      · rw [show H i j=1 from if_pos l,Int.mul_one];exact t i j i₀ j₀ (by simp [pos,l])
      simp [pos,flag,l]
    · simp [Z,j₀]
  · simp [Z,i₀]
theorem cutBound (r : Q p Y R Y=0) (s : 6≤Q p Y H Y) : 24≤faults p A := by
  have yy : Q p Y H Y≤Q p Y D Y := by
    unfold Q;apply mono;intro i _;apply mono;intro j _
    apply Int.mul_le_mul_of_nonneg_left _ (by have := b i;omega)
    apply Int.mul_le_mul_of_nonneg_right _ (by have := b j;omega)
    unfold flag pos;split <;> omega
  have t := rowBlock h w n Y
  rw [← splitQ _ _ Y,← splitQ R Y Y,r] at t
  have v := rowBlock h w n (Z Y)
  rw [← splitQ _ _ Y,← splitQ R _ Y,transpose (posSym h w) (Z Y) Y,
    transpose (negSym h w) (Z Y) Y] at v
  have u := liveTotal h w
  rw [four (flagSym h w) Y,four (negSym h w) Y,r] at u
  have b₁ := nonneg (p:=p) b (opposite b) (posNN (p:=p) (A:=A) w)
  have b₂ := nonneg (p:=p) b (opposite b) (flagNN (p:=p) (A:=A) w)
  have b₃ := nonneg (p:=p) (opposite b) (opposite b) (negNN (p:=p) (A:=A) w)
  obtain ⟨k,e⟩ := evenFaults h
  apply Classical.byContradiction;intro d
  have two := collapse (p:=p) (A:=A) w Y b 2 (by
    intro i j x y z;obtain ⟨a,c⟩ := boundEdge h w n Y b i j x y z;omega)
  have single := collapse (p:=p) (A:=A) w Y b 1 (by
    intro i j x y z;obtain ⟨a,c⟩ := boundEdge h w n Y b i j x y z;omega)
  omega
#print axioms cutBound
end Flux
namespace Pair
open Flux
variable (g f : Pair p) (w : W)
def rest (i : V) := g.overlap f i*(1-p.C i w)
theorem restBit : Binary (g.rest f w) := by
  intro i;unfold rest;rcases g.overlapBit h f i with a|a <;> rcases p.binary i w with t|t <;>
    rw [a,t] <;> decide
theorem active (l : g.z≠f.z) (x : p.C g.z w=1) (y : p.C f.z w=1)
    (i j : V) (r : A i j=1) (a : g.overlap f i=1) (b : g.overlap f j=1)
    (d : p.C i w=0) (e : p.C j w=0) : 0<flow p A w i j := by
  obtain ⟨i₁,i₂⟩ := g.both h f i a
  obtain ⟨j₁,j₂⟩ := g.both h f j b
  have t : grid p i j g.z=1 := by
    unfold grid;rw [meetSym i g.z,meetSym j g.z,(g.marked h i i₁).2,(g.marked h j j₁).2];decide
  have u : grid p i j f.z=1 := by
    unfold grid;rw [meetSym i f.z,meetSym j f.z,(f.marked h i i₂).2,(f.marked h j j₂).2];decide
  have z := atLeastTwo p.lines (fun q => grid p i j q*p.C q w)
    (by intro q;dsimp only;have := gridBit h i j (skewEdge h _ _ r) q
        rcases p.binary q w with s|s <;> rw [s] <;> omega)
    g.z f.z l (by dsimp only;rw [t,x];decide) (by dsimp only;rw [u,y];decide)
  change 2≤hits p i j w at z
  unfold flow defect;rw [r,d,e];omega
theorem restrictSign (l : g.z≠f.z) (x : p.C g.z w=1) (y : p.C f.z w=1)
    (i j : V) (a : g.rest f w i=1) (b : g.rest f w j=1) :
    Flux.neg p A w i j=0 ∧ flag p A w i j=A i j := by
  rcases h.bitA i j with t|t
  · simp [Flux.neg,flow,flag,t]
  have aux : ∀ k, g.rest f w k=1 → g.overlap f k=1 ∧ p.C k w=0 := by
    intro k u;unfold rest at u
    rcases g.overlapBit h f k with d|d <;> rcases p.binary k w with e|e <;> rw [d,e] at u <;> omega
  have := g.active h f w l x y i j t (aux i a).1 (aux j b).1 (aux i a).2 (aux j b).2
  unfold Flux.neg flag;split <;> omega
theorem signedBlock (l : g.z≠f.z) (x : p.C g.z w=1) (y : p.C f.z w=1) :
    Q p (g.rest f w) (Flux.neg p A w) (g.rest f w)=0 ∧
    Q p (g.rest f w) (flag p A w) (g.rest f w)=Q p (g.rest f w) A (g.rest f w) := by
  have a : ∀ i j, g.rest f w i*(Flux.neg p A w i j*g.rest f w j)=0 := by
    intro i j
    rcases g.restBit h f w i with r|r <;> rcases g.restBit h f w j with t|t <;>
      first | simp only [r,t,Int.mul_zero,Int.zero_mul] <;> done | rw [(g.restrictSign h f w l x y i j r t).1];simp
  constructor
  · unfold Q;simp only [a,constant,Int.mul_zero]
  · unfold Q;congr 1;funext i;congr 1;funext j
    rcases g.restBit h f w i with r|r <;> rcases g.restBit h f w j with t|t <;>
      first | simp only [r,t,Int.mul_zero,Int.zero_mul] <;> done | rw [(g.restrictSign h f w l x y i j r t).2]
theorem decomposition :
    g.inside f A=2*S L (fun i => g.star f w i*g.commonDeg f A i)+
      Q p (g.rest f w) A (g.rest f w) := by
  have a : ∀ i j, g.overlap f i*(A i j*g.overlap f j)=
      g.star f w i*(A i j*g.overlap f j)+g.overlap f i*(A i j*g.star f w j)+
      g.rest f w i*(A i j*g.rest f w j) := by
    intro i j;unfold star rest
    rcases h.bitA i j with r|r
    · simp [r]
    rcases p.binary i w with t|t
    · rcases p.binary j w with k|k <;> simp [t,k]
    · simp [t,adjacentOff h i j r w t]
  have z : ∀ i, g.overlap f i*g.commonDeg f A i=
      g.star f w i*g.commonDeg f A i+g.overlap f i*applyA p A (g.star f w) i+
      S L (fun j => g.rest f w i*(A i j*g.rest f w j)) := by
    intro i;have v := congrArg (S L) (funext (a i));rw [add,add,scale,scale,scale] at v;exact v
  have b : S L (fun i => g.overlap f i*applyA p A (g.star f w) i)=
      S L (fun i => g.star f w i*g.commonDeg f A i) := by
    rw [← adjoint h.sym];unfold commonDeg;congr 1;funext i;rw [Int.mul_comm]
  unfold inside Q;simp only [z,add,b];omega
theorem innerSix (n : p.lines.ls.length=2850) (a : g.u=f.u)
    (d : K g.z f.z=1) (x : g.Dense A) (y : f.Dense A)
    (q : p.C g.z w=1) (r : p.C f.z w=1) :
    6≤Q p (g.rest f w) A (g.rest f w) := by
  have e := g.shiftFormula h f a;unfold N at e
  have := g.starEight h f n a w q r;have := g.starDegree h f w
  have := g.decomposition h f w;have := g.mutualCost h f a
  have := g.allowance h n x;have := f.rich h n y;have := g.lowerShift h n f.z
  let M := fun i j => g.rest f w i*(A i j*g.rest f w j)
  have z : ∀ i j, M i j=M j i := by intro i j;unfold M;rw [h.sym i j];ac_rfl
  obtain ⟨k,c⟩ := parity M z (by intro i;simp [M,h.zero]) L
  change Q p (g.rest f w) A (g.rest f w)=2*k at c
  omega
theorem propagation (n : p.lines.ls.length=2850) (a : g.u=f.u)
    (d : K g.z f.z=1) (x : g.Dense A) (y : f.Dense A) : 24≤faults p A := by
  have l : g.z≠f.z := by intro r;rw [r,onDiag h] at d;contradiction
  obtain ⟨w,q,r⟩ := common _ _ d
  obtain ⟨u,v⟩ := g.signedBlock h f w l q r
  apply cutBound h w n _ (g.restBit h f w) u
  rw [v];exact g.innerSix h f w n a d x y q r
end Pair
namespace Flux
variable (w : W)
local notation "F" => flow p A w
local notation "D" => pos p A w
local notation "R" => neg p A w
local notation "H" => flag p A w
def bank (p : Boundary V W) (A : Matrix V) (w : W) (x y i : V) :=
  neg p A w x i+neg p A w y i
theorem negSupport (i j : V) : 0≤R i j ∧ R i j≤A i j := by
  rcases h.bitA i j with t|t
  · simp [neg,flow,t]
  unfold neg;rw [t];split <;> omega
theorem bankProps (x y : V) (t : 0<F x y) :
    Binary (bank p A w x y) ∧ bank p A w x y x=0 ∧ bank p A w x y y=0 := by
  have r := (link h w x y (by omega)).1
  have z : ∀ i, R i i=0 := by intro i;simp [neg,flow,h.zero]
  have k : R x y=0 := by unfold neg;split <;> omega
  refine ⟨?_,by unfold bank;rw [z,negSym h w y x,k];decide,by unfold bank;rw [z,k];decide⟩
  intro i;have b := adjacentBinary h x y r i;unfold near at b
  unfold bank;have := negSupport h w x i;have := negSupport h w y i;omega
theorem bankEdge (x y : V) (t : 0<F x y) (i j : V) (a : A i j=1) :
    bank p A w x y i+bank p A w x y j≤1 := by
  obtain ⟨b,c,d⟩ := bankProps h w x y t
  have := b i;have := b j
  by_cases i₁ : i=x
  · rw [i₁,c];omega
  by_cases i₂ : i=y
  · rw [i₂,d];omega
  by_cases j₁ : j=x
  · rw [j₁,c];omega
  by_cases j₂ : j=y
  · rw [j₂,d];omega
  have z := noPair h x y (link h w x y (by omega)).1 i j a i₁ i₂ j₁ j₂
  unfold near at z;unfold bank
  have := negSupport h w x i;have := negSupport h w x j
  have := negSupport h w y i;have := negSupport h w y j;omega
theorem away (x y : V) (t : 0<F x y) (M : Matrix V) (sy : Sym M)
    (a : ∀ i j, 0≤M i j) (s : ∀ i j, M i j≠0 → A i j=1) :
    2*Q p (bank p A w x y) M one+2*M x y≤Q p one M one := by
  let B := bank p A w x y
  obtain ⟨b,u,v⟩ := bankProps h w x y t
  have d : x≠y := by
    intro e;have l := (link h w x y (by omega)).1;rw [e,h.zero] at l;contradiction
  have r : ∀ i j, B i*M i j+M i j*B j+eqI x i*(eqI y j*M x y)+
      eqI y i*(eqI x j*M x y)≤M i j := by
    intro i j
    by_cases f : x=i ∧ y=j
    · obtain ⟨rfl,rfl⟩ := f;simp [B,u,v,eqI,d,Ne.symm d]
    by_cases k : y=i ∧ x=j
    · obtain ⟨rfl,rfl⟩ := k;rw [sy y x];simp [B,u,v,eqI,d,Ne.symm d]
    have e : eqI x i*(eqI y j*M x y)=0 := by
      by_cases l : x=i
      · simp [eqI,show y≠j from fun z => f ⟨l,z⟩]
      simp [eqI,l]
    have g : eqI y i*(eqI x j*M x y)=0 := by
      by_cases l : y=i
      · simp [eqI,show x≠j from fun z => k ⟨l,z⟩]
      simp [eqI,l]
    rw [e,g,Int.add_zero,Int.add_zero,Int.mul_comm (M i j),← Int.add_mul]
    by_cases m : M i j=0
    · simp [m]
    have := Int.mul_le_mul_of_nonneg_right (bankEdge h w x y t i j (s i j m)) (a i j)
    rw [Int.one_mul] at this;exact this
  have z := mono L _ _ (fun i _ => mono L _ _ (fun j _ => r i j))
  simp only [add,scale,right,deltaOne,Int.one_mul] at z
  have k := transpose (p:=p) sy B one
  change 2*Q p B M one+2*M x y≤_
  unfold Q one at k ⊢
  simp only [Int.mul_one,Int.one_mul,scale] at k ⊢;change 2*S L (fun i => B i*S L (M i))+2*M x y≤S L (fun i => S L (M i));omega
variable (n : p.lines.ls.length=2850)
include n
theorem bankSize (x y : V) (t : 0<F x y) :
    2*F x y≤S L (bank p A w x y) := by
  have b := term L (D x) (fun i _ => posNN w x i) y (p.lines.all y)
  have c := term L (D y) (fun i _ => posNN w y i) x (p.lines.all x)
  rw [posSym h w y x] at c
  have e : D x y=F x y := if_pos t
  unfold bank;rw [add,← rowFlow h w n,← rowFlow h w n];omega
theorem bankDemand (x y : V) (t : 0<F x y) :
    S L (bank p A w x y)≤Q p (bank p A w x y) H one ∧
    S L (bank p A w x y)≤Q p (bank p A w x y) D one := by
  have q : ∀ i, bank p A w x y i=1 → 1≤S L (D i) ∧ 1≤S L (H i) := by
    intro i k
    have r := term L (R i) (fun j _ => negNN w i j) x (p.lines.all _)
    have s := term L (R i) (fun j _ => negNN w i j) y (p.lines.all _)
    rw [negSym h w i x] at r;rw [negSym h w i y] at s
    have u : 1≤S L (D i) := by unfold bank at k;rw [rowFlow h w n];omega
    refine ⟨u,?_⟩
    apply Classical.byContradiction;intro l
    have m : D i=(fun _ => 0) := by
      funext j;have z := term L (H i) (fun k _ => flagNN w i k) j (p.lines.all _)
      unfold pos;split
      · next v => rw [show H i j=1 from if_pos v] at z;omega
      · rfl
    rw [m,constant,Int.mul_zero] at u;omega
  rw [byRow,byRow]
  constructor <;> apply mono <;> intro i _ <;> dsimp only <;>
    rcases (bankProps h w x y t).1 i with z|z <;>
      first | rw [z,Int.zero_mul];omega | have := q i z;rw [z,Int.one_mul];omega
theorem amplification (x y : V) (t : 0<F x y) :
    10*F x y+2≤faults p A := by
  have r := away h w x y t D (posSym h w) (posNN w) (by
    intro i j b;exact (link h w i j (by intro e;simp [pos,e] at b)).1)
  have s := away h w x y t H (flagSym h w) (flagNN w) (by
    intro i j b;exact (link h w i j (by intro e;simp [flag,e] at b)).1)
  rw [show D x y=F x y from if_pos t,rowBlock h w n one] at r
  rw [show H x y=1 from if_pos t] at s
  have := bankSize h w n x y t;have := bankDemand h w n x y t
  have := liveTotal h w;omega
theorem gap : faults p A=0 ∨ 12≤faults p A := by
  by_cases z : ∀ i j w, flow p A w i j≤0
  · left
    have t : ∀ i j, bad p A i j=0 := by
      intro i j;unfold bad;split
      · next q =>
        obtain ⟨d,w,e⟩ := q
        have k := extSum p.lines (flow p A w i) (fun _ => 0) (fun j => z i j w)
          (by rw [balanced h w n,constant,Int.mul_zero])
        have s := congrFun k j;change flow p A w i j=0 at s
        unfold flow at s;rw [d,Int.one_mul] at s;contradiction
      · rfl
    unfold faults;simp only [show ∀ i, bad p A i=(fun _ => 0) from fun i => funext (t i),
      constant,Int.mul_zero]
  right;apply Classical.byContradiction;intro l
  apply z;intro i j v;apply Classical.byContradiction;intro m
  have := amplification h v n i j (by omega);omega
#print axioms amplification
#print axioms gap
end Flux
theorem stable {I : Type} (B : Batch p I) (n : p.lines.ls.length=2850)
    (a : B.Dense A) (l : faults p A≤22) : B.ids.ls.length≤11 := by
  apply B.eleven h n _ a
  intro x y d
  rcases casesK h (B.G x).z (B.G y).z with ⟨r,_⟩|⟨_,r|r⟩
  · exact False.elim (B.different x y d r)
  · exact r
  have := (B.G x).propagation h (B.G y) n (by rw [B.same,B.same]) r (a x) (a y)
  omega
#print axioms stable
namespace Circuit
open Flux
def deg (p : Boundary V W) (M : Matrix V) (i : V) := S p.lines.ls (M i)
def size (p : Boundary V W) (M : Matrix V) := S p.lines.ls (deg p M)
def used (p : Boundary V W) (M : Matrix V) (i : V) : Int :=
  if 0<deg p M i then 1 else 0
structure EvenNet (p : Boundary V W) (A M : Matrix V) : Prop where
  sy : Sym M
  bit : ∀ i, Binary (M i)
  subgraph : ∀ i j, M i j≤A i j
  even : ∀ i, ∃ k, deg p M i=2*k
namespace EvenNet
variable {M : Matrix V} (b : EvenNet p A M)
include b
omit h in
theorem row (i : V) : 2*used p M i≤deg p M i ∧ 0≤deg p M i := by
  have a : 0≤deg p M i := nn L _ (by intro j _;have := b.bit i j;omega)
  obtain ⟨k,e⟩ := b.even i
  unfold used;split <;> omega
omit h in
theorem edge (i j : V) (a : M i j=1) : used p M i=1 := by
  have t := term L (M i) (fun k _ => by have := b.bit i k;omega) j (p.lines.all j)
  unfold used deg;exact if_pos (by omega)
omit h in
theorem count : 2*S L (used p M)≤size p M := by
  have z := mono L _ _ (fun i _ => (b.row i).1)
  rw [scale] at z;exact z
theorem paths (i k : V) :
    S L (fun j => M i j*M j k)≤1-M i k+eqI i k*(deg p M i-1) := by
  by_cases e : i=k
  · subst k
    have r : ∀ j, M i j*M j i=M i j := by
      intro j;rw [b.sy j i];rcases b.bit i j with t|t <;> rw [t] <;> decide
    simp only [r,show eqI i i=1 from if_pos rfl]
    have := b.subgraph i i;have := h.zero i;change deg p M i≤_;omega
  have a := mono L (fun j => M i j*M j k) (fun j => A i j*A k j) (by
    intro j _;dsimp only;rw [b.sy j k]
    exact Int.mul_le_mul (b.subgraph i j) (b.subgraph k j)
      (by have := b.bit k j;omega) (by have := h.bitA i j;omega))
  have z := h.path i k;change _+_+K i k=_ at z
  rw [show eqI i k=0 from if_neg e] at z ⊢
  have := meetPos (p:=p) i k;have := b.subgraph i k;omega
theorem growth (i : V) (a : used p M i=1) :
    2*deg p M i+1≤S L (used p M) := by
  have t := mono L (fun k => S L (fun j => M i j*M j k))
    (fun k => used p M k-M i k+eqI i k*(deg p M i-1)) (by
      intro k _;dsimp only
      by_cases c : used p M k=1
      · rw [c];exact b.paths h i k
      have z : ∀ j, M j k=0 := by
        intro j;apply (b.bit j k).resolve_right;intro r;apply c
        exact b.edge k j (by rw [b.sy];exact r)
      have d : i≠k := by intro e;subst k;contradiction
      simp only [z,Int.mul_zero,constant,show eqI i k=0 from if_neg d]
      unfold used;split <;> omega)
  rw [swap,add,sub,delta p.lines i (fun _ => deg p M i-1)] at t
  simp only [scale] at t
  have r := mono L (fun j => 2*M i j) (fun j => M i j*deg p M j) (by
    intro j _;dsimp only;rcases b.bit i j with u|u
    · simp [u]
    have v := b.row j;rw [b.edge j i (by rw [b.sy];exact u)] at v
    rw [u,Int.one_mul];omega)
  rw [scale] at r;unfold deg at *;omega
theorem minimum (i j : V) (a : M i j=1) : 10≤size p M := by
  have z := b.edge i j a;have t := b.row i;rw [z] at t
  have := b.growth h i z;have := b.count;omega
theorem regular (u : size p M≤16) (i : V) : deg p M i=2*used p M i := by
  obtain ⟨k,e⟩ := b.even i
  have t := b.row i;have q := b.count
  by_cases z : 0<deg p M i
  · have r : used p M i=1 := if_pos z
    have := b.growth h i r;omega
  rw [show used p M i=0 from if_neg z];omega
end EvenNet
def ink (T : Matrix V) (i j : V) : Int := if T i j=0 then 0 else 1
def minus (T : Matrix V) (i j : V) : Int := if T i j<0 then 1 else 0
structure Signed (p : Boundary V W) (A T : Matrix V) : Prop where
  sy : Sym T
  tri : ∀ i j, T i j= -1 ∨ T i j=0 ∨ T i j=1
  edges : ∀ i j, T i j≠0 → A i j=1
  zero : ∀ i, S p.lines.ls (T i)=0
namespace Signed
variable {T U : Matrix V} (b : Signed p A T) (c : Signed p A U)
include b
omit h in
theorem splitInk (i j : V) : ink T i j=T i j+2*minus T i j := by
  unfold ink minus;rcases b.tri i j with r|r|r <;> rw [r] <;> decide
omit h in
theorem degree (i : V) : deg p (ink T) i=2*S L (minus T i) := by
  unfold deg;rw [funext (b.splitInk i),add,b.zero,scale,Int.zero_add]
theorem net : EvenNet p A (ink T) where
  sy := by intro i j;unfold ink;rw [b.sy i j]
  bit := by intro i j;unfold ink;split <;> simp
  subgraph := by
    intro i j;unfold ink;split
    · have := h.bitA i j;omega
    · next z => have := b.edges i j z;omega
  even := fun i => ⟨_,b.degree i⟩
theorem multiple : ∃ k, size p (ink T)=4*k := by
  obtain ⟨k,t⟩ := parity (minus T) (by intro i j;unfold minus;rw [b.sy i j]) (by
    intro i
    have r : T i i=0 := by
      apply Classical.byContradiction;intro a;have := b.edges i i a;have := h.zero i;omega
    simp [minus,r]) L
  unfold size;rw [funext b.degree,scale,t];exact ⟨k,by omega⟩
theorem minimum (i j : V) (a : T i j≠0) : 12≤size p (ink T) := by
  have := (b.net h).minimum h i j (if_neg a)
  obtain ⟨k,t⟩ := b.multiple h;omega
end Signed
def diffNet (X Y : Matrix V) (i j : V) := X i j+Y i j-2*(X i j*Y i j)
namespace EvenNet
variable {X Y : Matrix V} (b : EvenNet p A X) (c : EvenNet p A Y)
include b c
omit h in
theorem difference : EvenNet p A (diffNet X Y) where
  sy := by intro i j;unfold diffNet;rw [b.sy i j,c.sy i j]
  bit := by
    intro i j;unfold diffNet
    rcases b.bit i j with x|x <;> rcases c.bit i j with y|y <;> rw [x,y] <;> decide
  subgraph := by
    intro i j;unfold diffNet
    have r := b.subgraph i j;have s := c.subgraph i j
    rcases b.bit i j with x|x <;> rcases c.bit i j with y|y <;> rw [x,y] <;> omega
  even := by
    intro i;obtain ⟨k,r⟩ := b.even i;obtain ⟨l,s⟩ := c.even i
    refine ⟨k+l-S L (fun j => X i j*Y i j),?_⟩
    unfold deg at *;unfold diffNet;rw [sub,add,scale]
    change S L (X i)+S L (Y i)-_=_
    omega
omit h in
theorem unionBound (r : ∀ i j, X i j≤bad p A i j)
    (s : ∀ i j, Y i j≤bad p A i j) :
    size p X+size p Y+size p (diffNet X Y)≤2*faults p A := by
  have t := mono L (fun i => S L (fun j => X i j+Y i j+diffNet X Y i j))
    (fun i => S L (fun j => 2*bad p A i j)) (by
      intro i _;apply mono;intro j _;dsimp only;unfold diffNet
      have := r i j;have := s i j
      rcases b.bit i j with x|x <;> rcases c.bit i j with y|y <;> rw [x,y] <;> omega)
  simp only [add,scale] at t;exact t
theorem same (r : ∀ i j, X i j≤bad p A i j) (s : ∀ i j, Y i j≤bad p A i j)
    (m : 12≤size p X) (l : 12≤size p Y) (u : faults p A≤16) : X=Y := by
  funext i j
  apply Classical.byContradiction;intro e
  have t : diffNet X Y i j=1 := by
    unfold diffNet
    rcases b.bit i j with x|x <;> rcases c.bit i j with y|y <;> rw [x,y] <;> omega
  have := (b.difference c).minimum h i j t;have := b.unionBound c r s;omega
end EvenNet
def fits (p : Boundary V W) (A T : Matrix V) := ∀ i j, ink T i j≤bad p A i j
def half (T U : Matrix V) (i j : V) := (T i j+U i j)/2
def flip (U : Matrix V) (i j : V) := -U i j
namespace Signed
variable {T U : Matrix V} (b : Signed p A T) (c : Signed p A U)
include b
omit h in
theorem reverseSign : Signed p A (flip T) where
  sy := by intro i j;unfold flip;rw [b.sy i j]
  tri := by intro i j;unfold flip;have := b.tri i j;omega
  edges := by intro i j e;unfold flip at e;exact b.edges i j (by omega)
  zero := by
    intro i;unfold flip
    rw [show (fun j => -T i j)=(fun j => (-1)*T i j) by funext j;simp,scale,b.zero];decide
include c
omit h in
theorem halves (e : ink T=ink U) : Signed p A (half T U) ∧
    ∀ i j, ink (half T U) i j≤ink T i j := by
  have z : ∀ i j, 2*half T U i j=T i j+U i j := by
    intro i j;have k := congrFun (congrFun e i) j;unfold ink at k
    unfold half;have := b.tri i j;have := c.tri i j;split at k <;> split at k <;> omega
  have d : ∀ i j, T i j=0 → half T U i j=0 := by
    intro i j a;have k := congrFun (congrFun e i) j;unfold ink at k
    have := z i j;split at k <;> split at k <;> omega
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro i j;unfold half;rw [b.sy i j,c.sy i j]
  · intro i j;have := z i j;have := b.tri i j;have := c.tri i j;omega
  · intro i j q;exact b.edges i j (fun a => q (d i j a))
  · intro i;have r := congrArg (S L) (funext (z i));rw [scale,add,b.zero,c.zero] at r
    change 2*S L (half T U i)=0+0 at r;omega
  · intro i j;have := d i j;unfold ink;split <;> split <;> omega
theorem aligned (r : fits p A T) (s : fits p A U) (u : faults p A≤16)
    (x y : V) (a : T x y≠0) (d : T x y=U x y) : T=U := by
  have e := (b.net h).same h (c.net h) r s (b.minimum h x y a)
    (c.minimum h x y (by omega)) u
  obtain ⟨v,l⟩ := b.halves c e
  have q : half T U x y≠0 := by unfold half;omega
  have f := (b.net h).same h (v.net h) r
    (fun i j => Int.le_trans (l i j) (r i j)) (b.minimum h x y a) (v.minimum h x y q) u
  funext i j
  have g := congrFun (congrFun e i) j
  have k := congrFun (congrFun f i) j
  have := b.tri i j;have := c.tri i j;unfold ink at g k;unfold half at k
  split at g <;> split at g <;> split at k <;> try omega
end Signed
theorem signed (n : p.lines.ls.length=2850) (u : faults p A≤16) (w : W) :
    Signed p A (flow p A w) where
  sy := sym h w
  tri := by
    intro i j;have := lower h w n i j
    by_cases t : 0<flow p A w i j
    · have := amplification h w n i j t;omega
    omega
  edges := fun i j a => (link h w i j a).1
  zero := balanced h w n
theorem fitsFlow (w : W) : fits p A (flow p A w) := by
  intro i j;unfold ink;split
  · exact badNonneg i j
  · next a => rw [(link h w i j a).2];decide
omit h in
theorem witness (x y : V) (a : bad p A x y=1) : ∃ w, flow p A w x y≠0 := by
  unfold bad at a;split at a
  · next t =>
    obtain ⟨r,w,q⟩ := t;exact ⟨w,by unfold flow;rw [r,Int.one_mul];exact q⟩
  · contradiction
theorem fullSupport (n : p.lines.ls.length=2850) (u : faults p A≤16)
    (w : W) (x y : V) (a : flow p A w x y≠0) : ink (flow p A w)=bad p A := by
  funext i j
  have b := signed h n u w
  by_cases t : bad p A i j=1
  · obtain ⟨q,d⟩ := witness i j t
    have c := signed h n u q
    rw [(b.net h).same h (c.net h) (fitsFlow h w) (fitsFlow h q)
      (b.minimum h x y a) (c.minimum h i j d) u,t]
    exact if_neg d
  have s := fitsFlow h w i j;have z : bad p A i j=0 := by unfold bad at t ⊢;split <;> split at t <;> first | contradiction | rfl
  unfold ink at *;split <;> split at s <;> omega
theorem signMode (n : p.lines.ls.length=2850) (u : faults p A≤16)
    (w : W) (x y : V) (a : flow p A w x y≠0) (q : W) :
    (∀ i j, flow p A q i j=0) ∨ flow p A q=flow p A w ∨ flow p A q=flip (flow p A w) := by
  by_cases t : ∀ i j, flow p A q i j=0
  · exact Or.inl t
  right
  have z : flow p A q x y≠0 := by
    apply Classical.byContradiction;intro e
    apply t;intro i j;apply Classical.byContradiction;intro f
    have k := congrFun (congrFun (fullSupport h n u q i j f) x) y
    rw [(link h w x y a).2,show ink (flow p A q) x y=0 from if_pos (by omega)] at k;omega
  have b := signed h n u w;have c := signed h n u q
  by_cases d : flow p A q x y=flow p A w x y
  · exact Or.inl (c.aligned h b (fitsFlow h q) (fitsFlow h w) u x y z d)
  right
  have l : fits p A (flip (flow p A w)) := by
    intro i j;simpa [ink,flip] using fitsFlow h w i j
  apply c.aligned h b.reverseSign (fitsFlow h q) l u x y z
  unfold flip;have := b.tri x y;have := c.tri x y;omega
theorem rankOne (n : p.lines.ls.length=2850) (u : faults p A≤16)
    (w : W) (x y : V) (a : flow p A w x y≠0) (q : W) (i j : V) :
    flow p A q i j=flow p A q x y*(flow p A w x y*flow p A w i j) := by
  have t := (signed h n u w).tri x y
  rcases signMode h n u w x y a q with z|z|z
  · rw [z,z,Int.zero_mul]
  · rw [z];rcases t with e|e|e <;> first | contradiction | simp [e]
  · rw [z];unfold flip;rcases t with e|e|e <;> first | contradiction | simp [e]
theorem classify (n : p.lines.ls.length=2850) (u : faults p A≤16) :
    faults p A=0 ∨ faults p A=12 ∨ faults p A=16 := by
  by_cases t : ∀ i j, bad p A i j=0
  · left;unfold faults;simp only [show ∀ i, bad p A i=(fun _ => 0) from fun i => funext (t i),
      constant,Int.mul_zero]
  right;apply Classical.byContradiction;intro e;apply t;intro i j
  by_cases a : bad p A i j=1
  · obtain ⟨w,z⟩ := witness i j a
    have b := signed h n u w
    obtain ⟨k,r⟩ := b.multiple h
    have m := b.minimum h i j z
    rw [fullSupport h n u w i j z] at r m
    change faults p A=4*k at r;change 12≤faults p A at m;omega
  unfold bad at a ⊢;split <;> split at a <;> first | contradiction | rfl
#print axioms rankOne
#print axioms classify
inductive Walk (M : Matrix V) (x : V) : V → Prop
  | start : Walk M x x
  | step {i j : V} : Walk M x i → M i j=1 → Walk M x j
def component (M : Matrix V) (x i j : V) : Int := if Walk M x i then M i j else 0
namespace EvenNet
variable {M : Matrix V} (b : EvenNet p A M)
include b
omit h in
theorem partNet (x : V) : EvenNet p A (component M x) where
  sy := by
    intro i j;unfold component;rw [b.sy j i];split <;> split
    · rfl
    · next r s => exact (b.bit i j).resolve_right (fun t => s (.step r t))
    · next r s => exact ((b.bit i j).resolve_right (fun t => r (.step s (by rw [b.sy];exact t)))).symm
    · rfl
  bit := by intro i j;unfold component;split;exact b.bit i j;simp
  subgraph := by
    intro i j;have := b.subgraph i j;have := b.bit i j;unfold component;split <;> omega
  even := by
    intro i;unfold deg component;by_cases r : Walk M x i
    · simp only [if_pos r];exact b.even i
    simp only [if_neg r,constant,Int.mul_zero];exact ⟨0,rfl⟩
omit h in
theorem pieces (x : V) :
    size p (component M x)+size p (diffNet M (component M x))=size p M := by
  have t : ∀ i j, component M x i j+diffNet M (component M x) i j=M i j := by
    intro i j;unfold diffNet component;split <;> rcases b.bit i j with e|e <;> rw [e] <;> decide
  unfold size deg;rw [← add];congr 1;funext i;rw [← add];exact congrArg (S L) (funext (t i))
theorem connected (u : size p M<20) (x y i j : V) (a : M x y=1) (c : M i j=1) :
    Walk M x i := by
  apply Classical.byContradiction;intro r
  have t := b.partNet x
  have s := t.minimum h x y (by unfold component;rw [if_pos Walk.start,a])
  have z := (b.difference t).minimum h i j (by unfold diffNet component;rw [if_neg r,c];decide)
  have := b.pieces x;omega
end EvenNet
structure Cycle (p : Boundary V W) (M : Matrix V) : Prop where
  symmetric : Sym M
  simple : ∀ i, M i i=0 ∧ Binary (M i)
  degrees : ∀ i, deg p M i=2*used p M i
  connected : ∀ x y i j, M x y=1 → M i j=1 → Walk M x i
  order : S p.lines.ls (used p M)=6 ∨ S p.lines.ls (used p M)=8
theorem cycle (n : p.lines.ls.length=2850) (u : faults p A≤16)
    (x y : V) (a : bad p A x y=1) : Cycle p (bad p A) := by
  obtain ⟨w,z⟩ := witness x y a
  have b := (signed h n u w).net h
  rw [fullSupport h n u w x y z] at b
  have m := b.minimum h x y a
  change 10≤faults p A at m
  have t := b.regular h u
  refine ⟨b.sy,fun i => ⟨by simp [bad,h.zero],b.bit i⟩,t,b.connected h (by
    change faults p A<20;omega),?_⟩
  have e : faults p A=2*S L (used p (bad p A)) := by
    change size p (bad p A)=_;unfold size;rw [funext t,scale]
  have := classify h n u;omega
theorem alternate (n : p.lines.ls.length=2850) (u : faults p A≤16)
    (i j k : V) (d : j≠k) (a : bad p A i j=1) (b : bad p A i k=1) (w : W) :
    defect p i j w+defect p i k w=0 := by
  have r := cycle h n u i j a
  have m := r.degrees i
  have z : used p (bad p A) i=1 := by
    have t := term L (bad p A i) (fun v _ => badNonneg i v) j (p.lines.all j)
    unfold used deg;exact if_pos (by omega)
  rw [z] at m
  have f := extSum p.lines (fun v => eqI j v+eqI k v) (bad p A i) (by
    intro v;dsimp only
    by_cases e : j=v
    · subst v;simp [eqI,Ne.symm d,a]
    by_cases l : k=v
    · subst v;simp [eqI,d,b]
    simp [eqI,e,l,badNonneg]) (by rw [add,deltaOne,deltaOne];exact m.symm)
  have g : ∀ v, flow p A w i v=eqI j v*defect p i j w+eqI k v*defect p i k w := by
    intro v
    by_cases e : j=v
    · subst v;unfold bad at a;split at a
      · next r => simp [flow,r.1,eqI,Ne.symm d]
      · contradiction
    by_cases l : k=v
    · subst v;unfold bad at b;split at b
      · next r => simp [flow,r.1,eqI,d]
      · contradiction
    have t := congrFun f v;simp [eqI,e,l] at t ⊢
    apply Classical.byContradiction;intro q;have := (link h w i v q).2;omega
  have k₀ := balanced h w n i
  rw [funext g,add,right,right,deltaOne,deltaOne,Int.one_mul,Int.one_mul] at k₀;exact k₀
#print axioms cycle
#print axioms alternate
variable {M : Matrix V} (b : EvenNet p A M) (u : size p M≤16)
local notation "J" => used p M
local notation "N" => S L J
include b u
theorem compressed (i k : V) :
    K i k*J k+M i k+S L (fun j => M i j*M k j)≤J k+9*eqI i k := by
  by_cases a : i=k
  · subst k
    have d : ∀ j, M i j*M i j=M i j := by
      intro j;rcases b.bit i j with t|t <;> rw [t] <;> decide
    rw [funext d,onDiag h i,show eqI i i=1 from if_pos rfl]
    change 8*J i+M i i+deg p M i≤_
    rw [b.regular h u];have := b.subgraph i i;have := h.zero i;unfold used;split <;> omega
  rw [show eqI i k=0 from if_neg a]
  by_cases r : J k=1
  · rw [r,Int.mul_one]
    have t := mono L (fun j => M i j*M k j) (fun j => A i j*A k j) (by
      intro j _;exact Int.mul_le_mul (b.subgraph i j) (b.subgraph k j)
        (by have := b.bit k j;omega) (by have := h.bitA i j;omega))
    have z := h.path i k;change _+_+K i k=_ at z;rw [show eqI i k=0 from if_neg a] at z
    have := b.subgraph i k;omega
  have d : ∀ j, M k j=0 := fun j => (b.bit k j).resolve_right (fun t => r (b.edge k j t))
  have s : J k=0 := by unfold used at *;split <;> split at r <;> first | contradiction | rfl
  simp only [s,b.sy i k,d,Int.mul_zero,constant];decide
theorem crossRow (i : V) : S L (fun k => K i k*J k)≤N+9-6*J i := by
  have t := mono L _ _ (fun k _ => compressed h b u i k)
  rw [add,add,add,scale,deltaOne,swap L L (fun k j => M i j*M k j)] at t
  have d : ∀ j, S L (fun k => M i j*M k j)=2*M i j := by
    intro j
    simp only [b.sy _ j,scale]
    change M j i*deg p M j=_
    rw [b.regular h u]
    rcases b.bit j i with a|a
    · simp [a]
    rw [b.edge j i a,a];decide
  rw [funext d,scale] at t
  have s := b.regular h u i;unfold deg at s
  change S L (fun k => K i k*J k)+S L (M i)+2*S L (M i)≤_ at t;omega
def loadAt (p : Boundary V W) (M : Matrix V) (w : W) :=
  S p.lines.ls (fun i => used p M i*p.C i w)
omit b u in
theorem firstMoment : S p.points.ls (loadAt p M)=N*8 := by
  unfold loadAt;rw [swap];simp only [scale,weight8 h,right]
theorem secondMoment :
    S p.points.ls (fun w => loadAt p M w*loadAt p M w)≤N*(N+3) := by
  have t : ∀ i, S p.points.ls (fun w => p.C i w*loadAt p M w)=S L (fun k => K i k*J k) := by
    intro i;unfold loadAt
    simp only [← scale];rw [swap];congr 1;funext k
    unfold meet;rw [← right];congr 1;funext w;ac_rfl
  have e : ∀ w, loadAt p M w*loadAt p M w=S L (fun i => J i*(p.C i w*loadAt p M w)) := by
    intro w;simp only [← Int.mul_assoc,right];rfl
  simp only [e];rw [swap];simp only [scale,t]
  rw [← right]
  apply mono;intro i _;dsimp only
  have z := crossRow h b u i
  by_cases r : J i=1
  · rw [r,Int.one_mul,Int.one_mul];rw [r] at z;omega
  have d : J i=0 := by unfold used at r ⊢;split <;> split at r <;> first | contradiction | rfl
  rw [d,Int.zero_mul,Int.zero_mul];omega
omit b u in
theorem avoided (n : p.lines.ls.length=2850) (v : faults p A≤16)
    (x y : V) (a : bad p A x y=1) (w : W) (r : defect p x y w≠0) :
    loadAt p (bad p A) w=0 := by
  have e : A x y=1 := by unfold bad at a;split at a;next d => exact d.1
                         contradiction
  have t := fullSupport h n v w x y (by unfold flow;rw [e,Int.one_mul];exact r)
  have z : ∀ i, used p (bad p A) i*p.C i w=0 := by
    intro i;rcases p.binary i w with l|l
    · rw [l,Int.mul_zero]
    have q : bad p A i=(fun _ => 0) := by
      funext j;rw [← t];unfold ink;apply if_pos
      unfold flow;rcases h.bitA i j with d|d
      · rw [d,Int.zero_mul]
      rw [endpoint h n i j (skewEdge h i j d) w l,Int.mul_zero]
    simp [used,deg,q,constant]
  unfold loadAt;rw [funext z,constant,Int.mul_zero]
omit b u in
theorem costRange (n : p.lines.ls.length=2850) (v : faults p A≤16)
    (x y : V) (a : bad p A x y=1) :
    ∃ r : Int, spreadCost p x y=2*r ∧ 1≤r ∧
      ((faults p A=12 ∧ r≤177) ∨ (faults p A=16 ∧ r≤174)) := by
  obtain ⟨w,z⟩ := witness x y a
  have g := (signed h n v w).net h
  rw [fullSupport h n v w x y z] at g
  have e := (link h w x y z).1
  have t : ∀ q, defect p x y q= -1 ∨ defect p x y q=0 ∨ defect p x y q=1 := by
    intro q;have s := (signed h n v q).tri x y;unfold flow at s;rw [e,Int.one_mul] at s;exact s
  let f := defect p x y
  let k := loadAt p (bad p A)
  let l := S L (used p (bad p A))
  have d : ∀ q, f q*f q=f q+2*(if f q<0 then 1 else 0) := by
    intro q;unfold f;rcases t q with r|r|r <;> rw [r] <;> decide
  have j : ∀ q, 2*(f q*f q)+3*k q≤2+k q*k q := by
    intro q
    by_cases r : f q=0
    · rw [r];by_cases s : k q≤1
      · have := Int.mul_nonneg (show 0≤1-k q by omega) (show 0≤2-k q by omega)
        simp only [Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one] at this;omega
      have := Int.mul_nonneg (show 0≤k q-1 by omega) (show 0≤k q-2 by omega)
      simp only [Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one] at this;omega
    have s : k q=0 := avoided h n v x y a q r
    rw [s];unfold f;rcases t q with y|y|y <;> rw [y] <;> decide
  have m := mono p.points.ls _ _ (fun q _ => j q)
  rw [add,scale,scale,add,constant,sizePoints h n,firstMoment h] at m
  have o := secondMoment h g v
  change S p.points.ls (fun q => k q*k q)≤l*(l+3) at o
  change 2*spreadCost p x y+3*(l*8)≤(400:Nat)*2+S p.points.ls (fun q => k q*k q) at m
  have i := term p.points.ls (fun q => f q*f q) (fun q _ => by
    dsimp only;unfold f;rcases t q with r|r|r <;> rw [r] <;> decide) w (p.points.all _)
  change f w*f w≤spreadCost p x y at i
  unfold flow at z;rw [e,Int.one_mul] at z
  have q : f w*f w=1 := by unfold f;rcases t w with r|r|r <;> first | contradiction | rw [r];decide
  have s : faults p A=2*l := by
    change size p (bad p A)=_;unfold size;rw [funext (g.regular h v),scale]
  refine ⟨S p.points.ls (fun q => if f q<0 then 1 else 0),?_⟩
  have y₀ : spreadCost p x y=2*S p.points.ls (fun q => if f q<0 then 1 else 0) := by
    unfold spreadCost;rw [funext d,add,scale,defectZero h n x y (skewEdge h x y e),Int.zero_add]
  have r := (cycle h n v x y a).order
  change l=6 ∨ l=8 at r
  rcases r with r|r <;> rw [r] at o <;> omega
#print axioms costRange
end Circuit
namespace Circuit
open Flux
namespace Nine
local notation "B" => bad p A
theorem signs (n : p.lines.ls.length=2850) (u : faults p A≤20) (w : W) :
    Signed p A (flow p A w) where
  sy := sym h w
  tri := by
    intro i j;have := lower h w n i j
    by_cases t : 0<flow p A w i j
    · have := amplification h w n i j t;omega
    omega
  edges := fun i j a => (link h w i j a).1
  zero := balanced h w n
omit h in
theorem badBit (i j : V) : B i j=0 ∨ B i j=1 := by unfold bad;split <;> simp
theorem badSym : Sym B := by
  intro i j;unfold bad;rw [h.sym i j]
  rw [show defect p i j=defect p j i from funext (defectSwap i j)]
omit h in
theorem badEdge (i j : V) (a : B i j=1) : A i j=1 := by
  unfold bad at a;split at a
  · next r => exact r.1
  contradiction
omit h in
theorem sizeLe {X Y : Matrix V} (e : ∀ i j, X i j≤Y i j) : size p X≤size p Y := by
  apply mono;intro i _;apply mono;intro j _;exact e i j
omit h in
theorem sizeEq {X Y : Matrix V} (e : ∀ i j, X i j≤Y i j) (m : size p X=size p Y) : X=Y := by
  have f := extSum p.lines (deg p X) (deg p Y) (fun i =>
    mono L _ _ (fun j _ => e i j)) m
  exact funext fun i => extSum p.lines _ _ (e i) (congrFun f i)
omit h in
theorem nonempty {X : Matrix V} (b : ∀ i, Binary (X i)) (s : 0<size p X) :
    ∃ i j, X i j=1 := by
  apply Classical.byContradiction;intro r
  have t : ∀ i, X i=fun _ => 0 := fun i => funext fun j =>
    (b i j).resolve_right (fun a => r ⟨i,j,a⟩)
  unfold size deg at s;simp only [t,constant,Int.mul_zero] at s;omega
omit h in
theorem outside {X : Matrix V} (b : ∀ i, Binary (X i)) (r : ∀ i j, X i j≤B i j)
    (s : size p X<faults p A) : ∃ i j, X i j=0 ∧ B i j=1 := by
  apply Classical.byContradiction;intro t
  have e : X=B := by
    funext i j
    have k : ¬(X i j=0 ∧ B i j=1) := fun u => t ⟨i,j,u⟩
    have := r i j;have := b i j;have := badBit (p:=p) (A:=A) i j;omega
  rw [e] at s;change faults p A<faults p A at s;omega
def both (X Y : Matrix V) (i j : V) := X i j*Y i j
variable {X Y : Matrix V} (b : EvenNet p A X) (c : EvenNet p A Y)
include b c
theorem intersectionEven : ∃ k, size p (both X Y)=2*k := by
  apply parity
  · intro i j;unfold both;rw [b.sy i j,c.sy i j]
  · intro i;have := b.bit i i;have := b.subgraph i i;have := h.zero i
    unfold both;rw [show X i i=0 by omega,Int.zero_mul]
omit h b c in
theorem differenceSize : size p (diffNet X Y)=size p X+size p Y-2*size p (both X Y) := by
  unfold size deg diffNet both;simp only [add,sub,scale]
theorem xorLower (r : ∃ k, size p X=4*k) (s : ∃ k, size p Y=4*k)
    (d : X≠Y) : 12≤size p (diffNet X Y) := by
  obtain ⟨k,m⟩ := r;obtain ⟨l,o⟩ := s;obtain ⟨j,t⟩ := intersectionEven h b c
  apply Classical.byContradiction;intro v;apply d;funext x y
  apply Classical.byContradiction;intro e
  have q : diffNet X Y x y=1 := by
    unfold diffNet;rcases b.bit x y with a|a <;> rcases c.bit x y with u|u <;> rw [a,u] <;> omega
  have := (b.difference c).minimum h x y q
  rw [differenceSize] at v this;omega
omit h b c in
theorem coverSum (X Y : Matrix V) (e : ∀ i j, X i j+Y i j+diffNet X Y i j≤2*B i j)
    (m : size p X+size p Y+size p (diffNet X Y)=2*faults p A) :
    ∀ i j, X i j+Y i j+diffNet X Y i j=2*B i j := by
  have t := sizeEq (p:=p) (X:=fun i j => X i j+Y i j+diffNet X Y i j)
    (Y:=fun i j => 2*B i j) e (by unfold size deg;simp only [add,scale];exact m)
  exact fun i j => congrFun (congrFun t i) j
omit b c in
theorem triple (n : p.lines.ls.length=2850) (s : faults p A=18) :
    ∃ X Y : Matrix V, (∃ w q, X=ink (flow p A w) ∧ Y=ink (flow p A q)) ∧ EvenNet p A X ∧ EvenNet p A Y ∧ EvenNet p A (diffNet X Y) ∧
      size p X=12 ∧ size p Y=12 ∧ size p (diffNet X Y)=12 ∧
      ∀ i j, X i j+Y i j+diffNet X Y i j=2*B i j := by
  obtain ⟨x,y,a⟩ := nonempty (p:=p) (X:=B) badBit (by change 0<faults p A;omega)
  obtain ⟨w,z⟩ := witness x y a
  have b := signs h n (by omega) w
  have r := fitsFlow h w
  obtain ⟨k,m⟩ := b.multiple h
  have o := sizeLe (p:=p) r;change size p _≤faults p A at o
  obtain ⟨i,j,f,g⟩ := outside (b.net h).bit r (by omega)
  obtain ⟨q,l⟩ := witness i j g
  have c := signs h n (by omega) q
  have t := fitsFlow h q
  have d : ink (flow p A w)≠ink (flow p A q) := by
    intro e;rw [e,show ink (flow p A q) i j=1 from if_neg l] at f;omega
  have v := xorLower h (b.net h) (c.net h) (b.multiple h) (c.multiple h) d
  have u := (b.net h).unionBound (c.net h) r t
  have := b.minimum h x y z;have := c.minimum h i j l
  refine ⟨_,_,⟨w,q,rfl,rfl⟩,b.net h,c.net h,(b.net h).difference (c.net h),by omega,by omega,by omega,
    coverSum _ _ ?_ (by omega)⟩
  intro i j;unfold diffNet
  have := r i j;have := t i j
  rcases (b.net h).bit i j with e|e <;> rcases (c.net h).bit i j with a|a <;>
    rw [e,a] <;> omega
omit b c
local notation "d" => deg p B
local notation "U" => used p B
local notation "N" => S L U
def branch (p : Boundary V W) (A : Matrix V) (i : V) : Int :=
  if deg p (bad p A) i=3 then 1 else 0
local notation "R" => branch p A
omit h in
theorem usedBit (i : V) : U i=0 ∨ U i=1 := by unfold used;split <;> simp
omit h in
theorem branchBit (i : V) : R i=0 ∨ R i=1 := by unfold branch;split <;> simp
omit h in
theorem uses (i j : V) (a : B i j=1) : U i=1 := by
  have := term L (B i) (fun k _ => badNonneg i k) j (p.lines.all j)
  unfold used deg;exact if_pos (by omega)
theorem paths (i k : V) :
    S L (fun j => B i j*B k j)≤U i*U k-B i k+eqI i k*(d i-U i) := by
  by_cases e : i=k
  · subst k
    have t : ∀ j, B i j*B i j=B i j := by
      intro j;rcases badBit (p:=p) (A:=A) i j with r|r <;> rw [r] <;> decide
    rw [funext t,show eqI i i=1 from if_pos rfl,show B i i=0 by simp [bad,h.zero]]
    change d i≤_
    rcases usedBit (p:=p) (A:=A) i with r|r <;> rw [r] <;> omega
  rw [show eqI i k=0 from if_neg e,Int.zero_mul,Int.add_zero]
  by_cases a : U i=1
  · by_cases c : U k=1
    · rw [a,c]
      have m : ∀ x y, B x y≤A x y := by
        intro x y;rcases badBit (p:=p) (A:=A) x y with r|r
        · have := h.bitA x y;omega
        rw [badEdge x y r,r];omega
      have t := mono L (fun j => B i j*B k j) (fun j => A i j*A k j)
        (fun j _ => Int.mul_le_mul (m i j) (m k j) (badNonneg k j) (by have := h.bitA i j;omega))
      have z := h.path i k;change _+_+K i k=_ at z;rw [show eqI i k=0 from if_neg e] at z
      have := meetPos (p:=p) i k;have := m i k;omega
    have t : ∀ j, B k j=0 := fun j => (badBit k j).resolve_right (fun r => c (uses k j r))
    have v := (usedBit k).resolve_right c
    simp only [badSym h i k,t,v,Int.mul_zero,constant];omega
  have t : ∀ j, B i j=0 := fun j => (badBit i j).resolve_right (fun r => a (uses i j r))
  have v := (usedBit i).resolve_right a
  simp only [t,v,Int.zero_mul,constant,Int.mul_zero];omega
theorem squareBound : S L (fun i => d i*d i)≤N*N-N := by
  have t := mono L _ _ (fun i _ => mono L _ _ (fun k _ => paths h i k))
  have a : ∀ i, S L (fun k => S L (fun j => B i j*B k j))=S L (fun j => B i j*d j) := by
    intro i;rw [swap];congr 1;funext j
    rw [scale,show (fun k => B k j)=B j from funext (fun k => badSym h k j)];rfl
  have v : ∀ i, S L (fun k => U i*U k-B i k+eqI i k*(d i-U i))=U i*N-U i := by
    intro i;rw [add,sub,scale,delta p.lines i (fun _ => d i-U i)]
    change U i*N-d i+(d i-U i)=_;omega
  simp only [a,v] at t;rw [sub,right,swap] at t
  have s : ∀ j, S L (fun i => B i j*d j)=d j*d j := by
    intro j;rw [right,show (fun i => B i j)=B j from funext (fun i => badSym h i j)];rfl
  rw [funext s] at t;exact t
structure Pack (p : Boundary V W) (A X Y Z : Matrix V) : Prop where
  one : EvenNet p A X
  two : EvenNet p A Y
  three : EvenNet p A Z
  sx : size p X=12
  sy : size p Y=12
  sz : size p Z=12
  total : ∀ i j, X i j+Y i j+Z i j=2*bad p A i j
namespace Pack
variable {Z : Matrix V} (t : Pack p A X Y Z)
include t
omit h in
theorem rotate : Pack p A Y Z X :=
  ⟨t.two,t.three,t.one,t.sy,t.sz,t.sx,fun i j => by have := t.total i j;omega⟩
omit h in
theorem contained (i j : V) : X i j≤B i j := by
  have := t.total i j;have := t.one.bit i j;have := t.two.bit i j;have := t.three.bit i j;omega
omit h in
theorem rows (i : V) : deg p X i+deg p Y i+deg p Z i=2*d i := by
  have z := congrArg (S L) (funext (t.total i));rw [add,add,scale] at z;exact z
theorem possibilities (i : V) :
    d i=0 ∨ d i=2 ∨ d i=3 := by
  have s : ∀ M, EvenNet p A M → size p M=12 → deg p M i=0 ∨ deg p M i=2 := by
    intro M b r;rw [b.regular h (by omega) i];unfold used;split <;> omega
  have a := s X t.one t.sx;have b := s Y t.two t.sy;have c := s Z t.three t.sz
  have m : deg p X i≤d i := mono L _ _ (fun j _ => t.contained i j)
  have m₁ : deg p Y i≤d i := mono L _ _ (fun j _ => t.rotate.contained i j)
  have m₂ : deg p Z i≤d i := mono L _ _ (fun j _ => t.rotate.rotate.contained i j)
  have := t.rows i;omega
theorem formula (i : V) : d i=2*U i+R i ∧ d i*d i=5*d i-6*U i := by
  have s := t.possibilities h i
  unfold branch used;rcases s with a|a|a <;> rw [a] <;> decide
theorem counts (e : faults p A=18) : N=8 ∧ S L R=2 := by
  have z : S L d=18 := e
  have f := congrArg (S L) (funext fun i => (t.formula h i).1)
  rw [add,scale,z] at f
  have g := congrArg (S L) (funext fun i => (t.formula h i).2)
  rw [sub,scale,scale,z] at g
  have q := squareBound h
  have a := nn L R (fun i _ => by have := branchBit (p:=p) (A:=A) i;omega)
  have b := nn L U (fun i _ => by have := usedBit (p:=p) (A:=A) i;omega)
  have l : 8≤N := by
    apply Classical.byContradiction;intro r
    have := Int.mul_le_mul (show N≤7 by omega) (show N≤7 by omega) b (by decide);omega
  by_cases v : N=9
  · have m := extSum p.lines (fun _ => 0) R (fun i => by dsimp only;have := branchBit (p:=p) (A:=A) i;omega)
      (by rw [constant,Int.mul_zero];omega)
    have k : EvenNet p A B := by
      refine ⟨badSym h,badBit,?_,?_⟩
      · intro i j;rcases badBit (p:=p) (A:=A) i j with r|r
        · have := h.bitA i j;omega
        rw [badEdge i j r,r];omega
      · intro i;have j := congrFun m i;change 0=R i at j
        have := t.formula h i;exact ⟨U i,by omega⟩
    obtain ⟨i,j,r,s⟩ := outside t.one.bit t.contained (by rw [t.sx,e];decide)
    have c := (k.difference t.one).minimum h i j (by unfold diffNet;rw [r,s];decide)
    have o : both B X=X := by
      funext i j;unfold both;have := t.contained i j
      rcases t.one.bit i j with y|y <;> rw [y] <;> have := k.bit i j <;> omega
    rw [differenceSize,o,t.sx] at c;change size p B=18 at e;omega
  omega
end Pack
def arm (p : Boundary V W) (A X : Matrix V) (i j : V) := bad p A i j-X i j
def inner (p : Boundary V W) (A X : Matrix V) (i : V) : Int :=
  if deg p (arm p A X) i=2 then 1 else 0
omit h in
theorem pairEq {f : V → Int} (k : Binary f) (s : S L f=2)
    (x y : V) (r : x≠y) (a : f x=1) (b : f y=1) : f=(fun i => eqI x i+eqI y i) := by
  symm;apply extSum p.lines
  · intro i;dsimp only
    by_cases e : x=i
    · subst i;simp [eqI,Ne.symm r,a]
    by_cases u : y=i
    · subst i;simp [eqI,r,b]
    simp [eqI,e,u];have := k i;omega
  rw [add,deltaOne,deltaOne,s];decide
namespace Pack
variable {Z : Matrix V} (t : Pack p A X Y Z)
local notation "M" => arm p A X
local notation "I₀" => inner p A X
include t
omit h in
theorem armBit (i j : V) : M i j=0 ∨ M i j=1 := by
  have := t.one.bit i j;have := t.contained i j;have := badBit (p:=p) (A:=A) i j
  unfold arm;omega
theorem armSym : Sym M := by intro i j;unfold arm;rw [badSym h i j,t.one.sy i j]
omit h in
theorem below (i j : V) : M i j≤B i j := by unfold arm;have := t.one.bit i j;omega
omit h in
omit t in
theorem armDegree (i : V) : deg p M i=d i-deg p X i := by unfold deg arm;rw [sub]
theorem types (i : V) :
    (R i=1 ∧ I₀ i=0 ∧ deg p M i=1) ∨
    (R i=0 ∧ I₀ i=1 ∧ deg p M i=2) ∨ (R i=0 ∧ I₀ i=0 ∧ deg p M i=0) := by
  have m := t.possibilities h i
  have l : deg p X i=0 ∨ deg p X i=2 := by
    rw [t.one.regular h (by rw [t.sx];decide)];unfold used;split <;> omega
  have z : deg p X i≤d i := mono L _ _ (fun j _ => t.contained i j)
  have q := t.rows i
  have a : deg p Y i≤2 := by
    rw [t.two.regular h (by rw [t.sy];decide)];unfold used;split <;> omega
  have b : deg p Z i≤2 := by
    rw [t.three.regular h (by rw [t.sz];decide)];unfold used;split <;> omega
  unfold branch inner;rw [armDegree (p:=p) (A:=A) (X:=X)];split <;> split <;> omega
theorem innerCount (e : faults p A=18) : S L I₀=2 := by
  have f : ∀ i, d i-deg p X i=R i+2*I₀ i := by
    intro i;have := t.types h i;have := armDegree (p:=p) (A:=A) (X:=X) i;omega
  have s := congrArg (S L) (funext f);rw [sub,add,scale,(t.counts h e).2] at s
  change faults p A-size p X=_ at s;rw [e,t.sx] at s;omega
theorem fourTerms (x y a b : V) (r : R=(fun i => eqI x i+eqI y i))
    (l : I₀=(fun i => eqI a i+eqI b i)) (i : V) :
    M x i+M y i+M a i+M b i=deg p M i := by
  have z : ∀ j, (R j+I₀ j)*M j i=M i j := by
    intro j;rw [t.armSym h i j]
    rcases t.types h j with ⟨u,v,_⟩|⟨u,v,_⟩|⟨u,v,w⟩
    · rw [u,v];simp
    · rw [u,v];simp
    have c := term L (M j) (fun k _ => by have := t.armBit j k;omega) i (p.lines.all i)
    change M j i≤deg p M j at c;have := t.armBit j i
    rw [show M j i=0 by omega,Int.mul_zero]
  have q := congrArg (S L) (funext z)
  simp only [r,l,Int.add_mul,add,delta] at q
  change M x i+M y i+(M a i+M b i)=deg p M i at q;omega
theorem path (e : faults p A=18) (x y : V) (r : x≠y) (s : R x=1) (v : R y=1) :
    ∃ a b, a≠b ∧ I₀ a=1 ∧ I₀ b=1 ∧ M x a=1 ∧ M a b=1 ∧ M b y=1 := by
  have l := pairEq (p:=p) branchBit (t.counts h e).2 x y r s v
  have z : Binary I₀ := by intro i;unfold inner;split <;> simp
  obtain ⟨a,b,dab,ha,hb⟩ := Residue.two p.lines I₀ z (by rw [t.innerCount h e];decide)
  have o := pairEq (p:=p) z (t.innerCount h e) a b dab ha hb
  have u := t.fourTerms h x y a b l o
  have zero : ∀ i, M i i=0 := by
    intro i;have := t.below i i;have := t.armBit i i;have q : B i i=0 := by simp [bad,h.zero]
    omega
  have f := u x;have g := u y;have j := u a;have k := u b
  have m : deg p M x=1 := by have := t.types h x;omega
  have n : deg p M y=1 := by have := t.types h y;omega
  have i : deg p M a=2 := by have := t.types h a;omega
  have p₀ : deg p M b=2 := by have := t.types h b;omega
  rw [zero,t.armSym h y x,t.armSym h a x,t.armSym h b x,m] at f
  rw [zero,t.armSym h a y,t.armSym h b y,n] at g
  rw [zero,t.armSym h b a,i] at j;rw [zero,p₀] at k
  have := t.armBit x y;have := t.armBit a b;have := t.armBit x a
  by_cases c : M x a=1
  · exact ⟨a,b,dab,ha,hb,c,by omega,by rw [t.armSym h b y];omega⟩
  exact ⟨b,a,Ne.symm dab,hb,ha,by omega,by rw [t.armSym h b a];omega,
    by rw [t.armSym h a y];omega⟩
end Pack
structure Leg (p : Boundary V W) (A : Matrix V) (x y a b : V) : Prop where
  different : a≠b
  da : deg p (bad p A) a=2
  db : deg p (bad p A) b=2
  left : bad p A x a=1
  mid : bad p A a b=1
  last : bad p A b y=1
namespace Pack
variable {Z : Matrix V} (t : Pack p A X Y Z)
include t
theorem privateDeg (a : V) (l : inner p A X a=1) : d a=2 ∧ deg p X a=0 := by
  have z := t.types h a;have k := armDegree (p:=p) (A:=A) (X:=X) a
  have j := t.possibilities h a;have := t.one.row a;unfold branch at z;split at z <;> omega
theorem separate (a b : V) (l : inner p A X a=1) (m : inner p A Y b=1) : a≠b := by
  intro e;subst b
  have := t.privateDeg h a l;have := t.rotate.privateDeg h a m;have := t.rows a
  have z : deg p Z a≤d a := mono L _ _ (fun j _ => t.rotate.rotate.contained a j)
  omega
theorem leg (e : faults p A=18) (x y : V) (r : x≠y) (s : R x=1) (v : R y=1) :
    ∃ a b, inner p A X a=1 ∧ inner p A X b=1 ∧ Leg p A x y a b ∧ X x a=0 ∧ Y x a=1 ∧ Z x a=1 := by
  obtain ⟨a,b,dab,ha,hb,f,g,k⟩ := t.path h e x y r s v
  have m : ∀ i j, arm p A X i j=1 → B i j=1 := by
    intro i j u;have := t.below i j;have := badBit (p:=p) (A:=A) i j;omega
  refine ⟨a,b,ha,hb,⟨dab,(t.privateDeg h a ha).1,(t.privateDeg h b hb).1,
    m x a f,m a b g,m b y k⟩,?_⟩
  have := m x a f;have := t.total x a;have := t.two.bit x a;have := t.three.bit x a
  unfold arm at f;omega
end Pack
omit h in
theorem rowExact (i j k : V) (a : d i=2) (r : j≠k) (b : B i j=1) (c : B i k=1) :
    B i=(fun z => eqI j z+eqI k z) := pairEq (p:=p) (f:=B i) (badBit i) a j k r b c
theorem internalFlow (n : p.lines.ls.length=2850)
    (i j k : V) (a : d i=2) (r : j≠k) (b : B i j=1) (c : B i k=1) (w : W) :
    flow p A w i j+flow p A w i k=0 := by
  let T := flow p A w
  have t : ∀ z, T i z=eqI j z*T i j+eqI k z*T i k := by
    intro z
    by_cases l : j=z
    · subst z;simp [eqI,Ne.symm r]
    by_cases l₁ : k=z
    · subst z;simp [eqI,r]
    simp [eqI,l,l₁];apply Classical.byContradiction;intro q
    have s := (link h w i z q).2;rw [rowExact i j k a r b c] at s;simp [eqI,l,l₁] at s
  have g : S L (T i)=0 := balanced h w n i
  rw [funext t,add,right,right,deltaOne,deltaOne,Int.one_mul,Int.one_mul] at g;exact g
theorem along (n : p.lines.ls.length=2850) {x y a b : V}
    (s : d x=3) (v : d y=3) (l : Leg p A x y a b) (w : W) :
    flow p A w a b= -flow p A w x a ∧ flow p A w b y=flow p A w x a := by
  have r : x≠b := by intro e;rw [e,l.db] at s;omega
  have q : a≠y := by intro e;rw [← e,l.da] at v;omega
  have t := internalFlow h n a x b l.da r (by rw [badSym h,l.left]) l.mid w
  have u := internalFlow h n b a y l.db q (by rw [badSym h,l.mid]) l.last w
  rw [sym h w a x] at t;rw [sym h w b a] at u;omega
theorem joint (n : p.lines.ls.length=2850) (x a b c : V)
    (s : d x=3) (u : a≠b) (v : b≠c) (r : c≠a)
    (f : B x a=1) (g : B x b=1) (k : B x c=1) (w : W) :
    flow p A w x a+flow p A w x b+flow p A w x c=0 := by
  have q := extSum p.lines (fun i => eqI a i+eqI b i+eqI c i) (B x) (by
    intro i;dsimp only
    by_cases e : a=i
    · subst i;simp [eqI,Ne.symm u,r,f]
    by_cases e₁ : b=i
    · subst i;simp [eqI,u,Ne.symm v,g]
    by_cases e₂ : c=i
    · subst i;simp [eqI,Ne.symm r,v,k]
    simp [eqI,e,e₁,e₂,badNonneg]) (by rw [add,add,deltaOne,deltaOne,deltaOne];exact s.symm)
  let T := flow p A w
  have t : ∀ i, T x i=eqI a i*T x a+eqI b i*T x b+eqI c i*T x c := by
    intro i
    by_cases e : a=i
    · subst i;simp [eqI,Ne.symm u,r]
    by_cases e₁ : b=i
    · subst i;simp [eqI,u,Ne.symm v]
    by_cases e₂ : c=i
    · subst i;simp [eqI,Ne.symm r,v]
    simp [eqI,e,e₁,e₂];apply Classical.byContradiction;intro l
    have g := (link h w x i l).2;rw [← q] at g;simp [eqI,e,e₁,e₂] at g
  have m : S L (T x)=0 := balanced h w n x
  rw [funext t,add,add,right,right,right,deltaOne,deltaOne,deltaOne] at m
  simp only [Int.one_mul] at m;exact m
def edge (x y i j : V) : Prop := (i=x ∧ j=y) ∨ (i=y ∧ j=x)
def route (x y a b i j : V) : Prop := edge x a i j ∨ edge a b i j ∨ edge b y i j
structure Theta (p : Boundary V W) (A : Matrix V) (x y a b c f g k : V) : Prop where
  distinct : x≠y
  source : deg p (bad p A) x=3
  sink : deg p (bad p A) y=3
  first : Leg p A x y a b
  second : Leg p A x y c f
  third : Leg p A x y g k
  abcf : a≠c ∧ a≠f ∧ b≠c ∧ b≠f
  cfgk : c≠g ∧ c≠k ∧ f≠g ∧ f≠k
  gkab : g≠a ∧ g≠b ∧ k≠a ∧ k≠b
  cover : ∀ i j, bad p A i j=1 → route x y a b i j ∨ route x y c f i j ∨ route x y g k i j
namespace Pack
variable {Z : Matrix V} (t : Pack p A X Y Z)
include t
theorem covers (e : faults p A=18) {x y a b : V} (r : x≠y) (s : R x=1) (v : R y=1)
    (l : inner p A X a=1) (m : inner p A X b=1) (g : Leg p A x y a b)
    (i j : V) (q : arm p A X i j=1) : route x y a b i j := by
  have z := pairEq (p:=p) branchBit (t.counts h e).2 x y r s v
  have w := pairEq (p:=p) (f:=inner p A X) (by intro k;unfold inner;split <;> simp)
    (t.innerCount h e) a b g.different l m
  have dx : d x=3 := by unfold branch at s;split at s <;> omega
  have dy : d y=3 := by unfold branch at v;split at v <;> omega
  have row : ∀ u v, inner p A X u=1 → B u v=1 → arm p A X u v=1 := by
    intro u v a b
    have k := term L (X u) (fun j _ => by have := t.one.bit u j;omega) v (p.lines.all v)
    change X u v≤deg p X u at k;have := t.privateDeg h u a;have := t.one.bit u v;unfold arm;omega
  have p₁ : arm p A X x a=1 := by rw [t.armSym h];exact row a x l (by rw [badSym h,g.left])
  have p₂ : arm p A X y b=1 := by rw [t.armSym h];exact row b y m g.last
  have unit : ∀ u v, R u=1 → arm p A X u v=1 → ∀ j, arm p A X u j=1 → j=v := by
    intro u v c dd j a
    by_cases k : j=v
    · exact k
    have f := atLeastTwo p.lines (arm p A X u) (fun j => by have := t.armBit u j;omega) j v k a dd
    change 2≤deg p (arm p A X) u at f;have := t.types h u;omega
  have u : B i j=1 := by have := t.below i j;have := badBit (p:=p) (A:=A) i j;omega
  by_cases hx : i=x
  · subst i;exact Or.inl (Or.inl ⟨rfl,unit x a s p₁ j q⟩)
  by_cases hy : i=y
  · subst i;exact Or.inr (Or.inr (Or.inr ⟨rfl,unit y b v p₂ j q⟩))
  by_cases ha : i=a
  · subst i
    rw [rowExact a x b g.da (by intro t;rw [t,g.db] at dx;omega)
      (by rw [badSym h,g.left]) g.mid] at u
    by_cases k : x=j
    · exact Or.inl (Or.inr ⟨rfl,k.symm⟩)
    by_cases f : b=j
    · exact Or.inr (Or.inl (Or.inl ⟨rfl,f.symm⟩))
    simp [eqI,k,f] at u
  by_cases hb : i=b
  · subst i
    rw [rowExact b a y g.db (by intro t;rw [← t,g.da] at dy;omega)
      (by rw [badSym h,g.mid]) g.last] at u
    by_cases k : a=j
    · exact Or.inr (Or.inl (Or.inr ⟨rfl,k.symm⟩))
    by_cases f : y=j
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,f.symm⟩))
    simp [eqI,k,f] at u
  have c := t.types h i;rw [z,w] at c
  simp [eqI,Ne.symm hx,Ne.symm hy,Ne.symm ha,Ne.symm hb] at c
  have k := term L (arm p A X i) (fun j _ => by have := t.armBit i j;omega) j (p.lines.all j)
  change arm p A X i j≤deg p (arm p A X) i at k;omega
end Pack
def unitMinor (p : Boundary V W) (A : Matrix V) (x a c : V) :=
  ∃ w q, flow p A w x a=0 ∧ flow p A q x c=0 ∧
    (flow p A w x c=1 ∨ flow p A w x c= -1) ∧ (flow p A q x a=1 ∨ flow p A q x a= -1)
theorem theta (n : p.lines.ls.length=2850) (e : faults p A=18) :
    ∃ x y a b c f g k, Theta p A x y a b c f g k ∧ unitMinor p A x a c := by
  obtain ⟨X,Y,⟨w,q,r₁,r₂⟩,o,t,v,i,j,z,dd⟩ := triple h n e
  have T : Pack p A X Y (diffNet X Y) := ⟨o,t,v,i,j,z,dd⟩
  obtain ⟨x,y,r,s,l⟩ := two p.lines R branchBit (by rw [(T.counts h e).2];decide)
  obtain ⟨a,b,ha,hb,m,xa,ya,_⟩ := T.leg h e x y r s l
  obtain ⟨c,f,hc,hf,u,yc,_,xc⟩ := T.rotate.leg h e x y r s l
  obtain ⟨g,k,hg,hk,v,_,_,_⟩ := T.rotate.rotate.leg h e x y r s l
  refine ⟨x,y,a,b,c,f,g,k,⟨r,?_,?_,m,u,v,⟨T.separate h a c ha hc,T.separate h a f ha hf,
    T.separate h b c hb hc,T.separate h b f hb hf⟩,⟨T.rotate.separate h c g hc hg,
    T.rotate.separate h c k hc hk,T.rotate.separate h f g hf hg,T.rotate.separate h f k hf hk⟩,
    ⟨T.rotate.rotate.separate h g a hg ha,T.rotate.rotate.separate h g b hg hb,
    T.rotate.rotate.separate h k a hk ha,T.rotate.rotate.separate h k b hk hb⟩,?_⟩,w,q,?_⟩
  · unfold branch at s;split at s <;> omega
  · unfold branch at l;split at l <;> omega
  · intro i j h₀
    by_cases α : X i j=0
    · exact Or.inl (T.covers h e r s l ha hb m i j (by unfold arm;rw [h₀,α];decide))
    by_cases β : Y i j=0
    · exact Or.inr (Or.inl (T.rotate.covers h e r s l hc hf u i j (by unfold arm;rw [h₀,β];decide)))
    exact Or.inr (Or.inr (T.rotate.rotate.covers h e r s l hg hk v i j (by
      unfold arm;have := o.bit i j;have := t.bit i j;have := T.total i j;omega)))
  rw [r₁] at xa xc;rw [r₂] at ya yc
  have := (signs h n (by omega) w).tri x c;have := (signs h n (by omega) q).tri x a
  simp [ink] at xa xc ya yc;omega
#print axioms theta
def profile (p : Boundary V W) (A : Matrix V) (i j : V) (w : W) := flow p A w i j
local notation "F" => profile p A
theorem onRoute (n : p.lines.ls.length=2850) {x y a b : V}
    (s : d x=3) (v : d y=3) (l : Leg p A x y a b) (i j : V) (r : route x y a b i j) :
    F i j=F x a ∨ F i j=fun w => -F x a w := by
  have m : F a b=fun w => -F x a w := funext fun w => (along h n s v l w).1
  have u : F b y=F x a := funext fun w => (along h n s v l w).2
  have z : ∀ i j, F i j=F j i := fun i j => funext fun w => sym h w i j
  rcases r with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact Or.inl rfl
  · exact Or.inl (z _ _)
  · exact Or.inr m
  · exact Or.inr ((z _ _).trans m)
  · exact Or.inl u
  · exact Or.inl ((z _ _).trans u)
namespace Theta
variable {x y a b c f g k : V} (t : Theta p A x y a b c f g k)
include t
theorem sumZero (n : p.lines.ls.length=2850) (w : W) : F x a w+F x c w+F x g w=0 :=
  joint h n x a c g t.source t.abcf.1 t.cfgk.1 t.gkab.1 t.first.left t.second.left t.third.left w
theorem factor (n : p.lines.ls.length=2850) (i j : V) :
    ∃ α β : Int, (α=0 ∨ β=0 ∨ α=β) ∧ -1≤α ∧ α≤1 ∧ -1≤β ∧ β≤1 ∧
      ∀ w, F i j w=α*F x a w+β*F x c w := by
  by_cases z : B i j=1
  · rcases t.cover i j z with r|r|r
    · rcases onRoute h n t.source t.sink t.first i j r with q|q
      · exact ⟨1,0,by simp [q]⟩
      exact ⟨-1,0,by simp [q]⟩
    · rcases onRoute h n t.source t.sink t.second i j r with q|q
      · exact ⟨0,1,by simp [q]⟩
      exact ⟨0,-1,by simp [q]⟩
    rcases onRoute h n t.source t.sink t.third i j r with q|q
    · refine ⟨-1,-1,by simp [q];intro w;have := t.sumZero h n w;omega⟩
    refine ⟨1,1,by simp [q];intro w;have := t.sumZero h n w;omega⟩
  refine ⟨0,0,?_⟩;simp;intro w
  apply Classical.byContradiction;intro l;exact z (link h w i j l).2
end Theta
theorem classification (n : p.lines.ls.length=2850) (e : faults p A=18) :
    ∃ x y a b c f g k, Theta p A x y a b c f g k ∧ unitMinor p A x a c ∧
    (∀ w, F x a w+F x c w+F x g w=0) ∧
    (∀ i j, ∃ α β : Int, (α=0 ∨ β=0 ∨ α=β) ∧ -1≤α ∧ α≤1 ∧ -1≤β ∧ β≤1 ∧
      ∀ w, F i j w=α*F x a w+β*F x c w) := by
  obtain ⟨x,y,a,b,c,f,g,k,t,z⟩ := theta h n e
  exact ⟨x,y,a,b,c,f,g,k,t,z,t.sumZero h n,t.factor h n⟩
#print axioms classification
end Nine
end Circuit
namespace Circuit
open Flux Nine
namespace Probes
local notation "B" => bad p A
local notation "D" => deg p B
local notation "U" => used p B
local notation "N" => S L U
structure Code (p : Boundary V W) (A X : Matrix V) : Prop where
  net : EvenNet p A X
  mult : ∃ k, size p X=4*k
  bound : ∀ i j, X i j≤bad p A i j
namespace Code
variable {X Y : Matrix V} (b : Code p A X) (c : Code p A Y)
include b
theorem minSize (i j : V) (a : X i j=1) : 12≤size p X := by
  have := b.net.minimum h i j a;obtain ⟨k,e⟩ := b.mult;omega
include c
theorem xorCode : Code p A (diffNet X Y) := by
  refine ⟨b.net.difference c.net,?_,?_⟩
  · obtain ⟨k,e⟩ := b.mult;obtain ⟨l,r⟩ := c.mult
    obtain ⟨j,z⟩ := intersectionEven h b.net c.net
    rw [differenceSize];exact ⟨k+l-j,by omega⟩
  intro i j;have := b.bound i j;have := c.bound i j
  unfold diffNet;rcases b.net.bit i j with r|r <;> rcases c.net.bit i j with s|s <;>
    rw [r,s] <;> omega
end Code
def big (p : Boundary V W) (A : Matrix V) (i : V) : Int := if deg p (bad p A) i≥3 then 1 else 0
local notation "R" => big p A
theorem floorDeg (n : p.lines.ls.length=2850) (i : V) : D i=0 ∨ 2≤D i := by
  by_cases u : 0<D i
  · right
    obtain ⟨j,a⟩ := pick p.lines (B i) (badBit i) u
    obtain ⟨w,q⟩ := witness i j a
    apply Classical.byContradiction;intro z
    have r : ∀ k, flow p A w i k=eqI j k*flow p A w i j := by
      intro k;by_cases e : j=k
      · subst k;simp [eqI]
      simp [eqI,e];apply Classical.byContradiction;intro l
      exact z (atLeastTwo p.lines (B i) (fun v => badNonneg i v) j k e a (link h w i k l).2)
    have t := balanced h w n i;rw [funext r,right,deltaOne,Int.one_mul] at t;contradiction
  have s : 0≤D i := nn L _ (fun j _ => badNonneg i j);omega
def charge (p : Boundary V W) (A X : Matrix V) := S p.lines.ls (fun i => big p A i*deg p X i)
theorem upper (n : p.lines.ls.length=2850) (m : faults p A≤22) :
    charge p A B≤12 := by
  have e : S L D≤22 := m
  have a : ∀ i, 5*D i-6*U i≤D i*D i := by
    intro i;rcases floorDeg h n i with r|r
    · unfold used;rw [r];decide
    rw [show U i=1 from if_pos (by omega)]
    by_cases t : D i=2
    · rw [t];decide
    have := Int.mul_nonneg (show 0≤D i-2 by omega) (show 0≤D i-3 by omega)
    simp only [Int.mul_sub,Int.sub_mul] at this;omega
  have k := mono L _ _ (fun i _ => a i);rw [sub,scale,scale] at k
  have z := squareBound h
  have y : S L D-2*N≤4 := by
    apply Classical.byContradiction;intro r
    obtain ⟨j,t⟩ := evenFaults h;change S L D=2*j at t
    have d : 0≤N := nn L _ (fun i _ => by have := usedBit (p:=p) (A:=A) i;omega)
    have u : N≤8 := by omega
    have := Int.mul_le_mul_of_nonneg_right u d;omega
  have x := mono L (fun i => R i*D i) (fun i => 3*(D i-2*U i)) (by
    intro i _;dsimp only;have := floorDeg h n i;unfold big used;split <;> split <;> omega)
  rw [scale,sub,scale] at x;unfold charge;omega
def tag (X Y Z : Matrix V) (a b c : Int) (i j : V) : Int :=
  if X i j=a ∧ Y i j=b ∧ Z i j=c then 1 else 0
def Bit (a : Int) := a=0 ∨ a=1
variable {X Y Z : Matrix V} (x : Code p A X) (y : Code p A Y) (z : Code p A Z)
include x y z
variable {a b c : Int} (l : a≠0 ∨ b≠0 ∨ c≠0)
local notation "M" => tag X Y Z a b c
omit h x y z in
theorem tagBit (i j : V) : M i j=0 ∨ M i j=1 := by unfold tag;split <;> simp
omit h in
theorem tagSym : Sym M := by
  intro i j;unfold tag;rw [x.net.sy,y.net.sy,z.net.sy]
include l
omit h in
theorem below (i j : V) : M i j≤B i j := by
  have := x.bound i j;have := y.bound i j;have := z.bound i j
  have := x.net.bit i j;have := y.net.bit i j;have := z.net.bit i j
  unfold tag;split <;> omega
theorem evenSmall (n : p.lines.ls.length=2850) (i : V) (r : R i=0) :
    ∃ k, deg p M i=2*k := by
  have u : D i=0 ∨ D i=2 := by
    have := floorDeg h n i;unfold big at r;split at r <;> omega
  by_cases e : ∃ j, M i j=1
  · obtain ⟨j,k⟩ := e
    have v := below x y z l i j
    have w := term L (B i) (fun t _ => badNonneg i t) j (p.lines.all j)
    change B i j≤D i at w
    have t : D i=2 := by omega
    have same : ∀ T, Code p A T → ∀ s, B i s=1 → T i s=T i j := by
      intro T q s f
      obtain ⟨g,hg⟩ := q.net.even i
      have m := mono L _ _ (fun d _ => q.bound i d)
      change deg p T i≤D i at m
      have o := term L (T i) (fun d _ => by have := q.net.bit i d;omega) j (p.lines.all j)
      have p₁ := term L (T i) (fun d _ => by have := q.net.bit i d;omega) s (p.lines.all s)
      change T i j≤deg p T i at o;change T i s≤deg p T i at p₁
      by_cases r₁ : deg p T i=2
      · have := badBit (p:=p) (A:=A) i j;rw [extSum p.lines (T i) (B i) (q.bound i) (r₁.trans t.symm),f];omega
      have := q.net.bit i j;have := q.net.bit i s;omega
    have d : M i=B i := by
      funext s
      rcases badBit (p:=p) (A:=A) i s with f|f
      · have := below x y z l i s;have := tagBit (X:=X) (Y:=Y) (Z:=Z) (a:=a) (b:=b) (c:=c) i s;omega
      unfold tag at k ⊢;rw [same X x s f,same Y y s f,same Z z s f,k,f]
    exact ⟨1,by unfold deg;rw [d];exact t⟩
  have t : M i=fun _ => 0 := funext fun j => (tagBit i j).resolve_right (fun u => e ⟨j,u⟩)
  exact ⟨0,by unfold deg;rw [t,constant,Int.mul_zero];decide⟩
theorem lowerCharge (n : p.lines.ls.length=2850) (u : 0<size p M) (v : size p M<10) :
    2≤charge p A M := by
  have w : ∀ i, ∃ k, deg p M i=R i*deg p M i+2*k := by
    intro i;by_cases t : R i=0
    · obtain ⟨k,e⟩ := evenSmall h x y z l n i t
      exact ⟨k,by rw [t,Int.zero_mul,Int.zero_add,e]⟩
    exact ⟨0,by have r : R i=1 := by unfold big at t ⊢;split <;> split at t <;> first | contradiction | rfl
                rw [r,Int.one_mul];omega⟩
  let f := fun i => Classical.choose (w i)
  have e : ∀ i, deg p M i=R i*deg p M i+2*f i := fun i => Classical.choose_spec (w i)
  have k := congrArg (S L) (funext e);rw [add,scale] at k
  change size p M=charge p A M+2*S L f at k
  have s : Sym M := tagSym x y z
  obtain ⟨j,r⟩ := parity M s (by
    intro i;have := below x y z l i i;have := tagBit (X:=X) (Y:=Y) (Z:=Z) (a:=a) (b:=b) (c:=c) i i
    have t : B i i=0 := by simp [bad,h.zero]
    omega) L
  change size p M=2*j at r
  have g : ∀ i, 0≤R i*deg p M i := by
    intro i;apply Int.mul_nonneg
    · unfold big;split <;> decide
    apply nn;intro q _;have := tagBit (X:=X) (Y:=Y) (Z:=Z) (a:=a) (b:=b) (c:=c) i q;omega
  have a₀ : 0≤charge p A M := nn L _ (fun i _ => g i)
  apply Classical.byContradiction;intro o
  have eq : charge p A M=0 := by omega
  have t : EvenNet p A M := by
    refine ⟨s,tagBit,?_,?_⟩
    · intro i q;apply Int.le_trans (below x y z l i q)
      rcases badBit (p:=p) (A:=A) i q with m|m
      · have := h.bitA i q;omega
      rw [badEdge i q m,m];omega
    intro i
    have y₁ := term L _ (fun j _ => g j) i (p.lines.all i)
    change R i*deg p M i≤charge p A M at y₁
    exact ⟨f i,by have := e i;have := g i;omega⟩
  obtain ⟨i,q,r⟩ := nonempty t.bit u
  have := t.minimum h i q r;omega
omit l

local notation "E" => diffNet X Y
local notation "G" => diffNet X Z
local notation "H" => diffNet Y Z
local notation "J" => diffNet (diffNet X Y) Z
def sum7 (X Y Z : Matrix V) (i j : V) :=
  X i j+Y i j+Z i j+diffNet X Y i j+diffNet X Z i j+
    diffNet Y Z i j+diffNet (diffNet X Y) Z i j
omit h in
theorem sumLimit (i j : V) : sum7 X Y Z i j≤4*B i j := by
  have b := x.bound i j;have c := y.bound i j;have f := z.bound i j
  unfold sum7 diffNet
  rcases x.net.bit i j with q|q <;> rcases y.net.bit i j with r|r <;>
    rcases z.net.bit i j with t|t <;> rw [q,r,t] <;> omega
omit h in
theorem limit :
    size p X+size p Y+size p Z+size p E+size p G+size p H+size p J≤4*faults p A := by
  have t := sizeLe (p:=p) (X:=sum7 X Y Z) (Y:=fun i j => 4*B i j) (sumLimit x y z)
  unfold size deg sum7 at t;simp only [add,scale] at t;exact t
omit h in
theorem weight100 :
    4*size p (tag X Y Z 1 0 0)=
      size p X + size p E + size p G + size p J -
        (size p Y + size p Z + size p H) := by
  have a : ∀ i j, 4*tag X Y Z 1 0 0 i j=
      X i j + E i j + G i j + J i j - (Y i j + Z i j + H i j) := by
    intro i j;unfold tag diffNet
    rcases x.net.bit i j with q|q <;> rcases y.net.bit i j with r|r <;>
      rcases z.net.bit i j with t|t <;> rw [q,r,t] <;> decide
  have v := congrArg (S L) (funext fun i => congrArg (S L) (funext (a i)))
  simp only [scale,sub,add] at v;exact v
omit h in
theorem weight010 :
    4*size p (tag X Y Z 0 1 0)=
      size p Y + size p E + size p H + size p J -
        (size p X + size p Z + size p G) := by
  have a : ∀ i j, 4*tag X Y Z 0 1 0 i j=
      Y i j + E i j + H i j + J i j - (X i j + Z i j + G i j) := by
    intro i j;unfold tag diffNet
    rcases x.net.bit i j with q|q <;> rcases y.net.bit i j with r|r <;>
      rcases z.net.bit i j with t|t <;> rw [q,r,t] <;> decide
  have v := congrArg (S L) (funext fun i => congrArg (S L) (funext (a i)))
  simp only [scale,sub,add] at v;exact v
omit h in
theorem weight001 :
    4*size p (tag X Y Z 0 0 1)=
      size p Z + size p G + size p H + size p J -
        (size p X + size p Y + size p E) := by
  have a : ∀ i j, 4*tag X Y Z 0 0 1 i j=
      Z i j + G i j + H i j + J i j - (X i j + Y i j + E i j) := by
    intro i j;unfold tag diffNet
    rcases x.net.bit i j with q|q <;> rcases y.net.bit i j with r|r <;>
      rcases z.net.bit i j with t|t <;> rw [q,r,t] <;> decide
  have v := congrArg (S L) (funext fun i => congrArg (S L) (funext (a i)))
  simp only [scale,sub,add] at v;exact v
omit h in
theorem weight110 :
    4*size p (tag X Y Z 1 1 0)=
      size p X + size p Y + size p G + size p H -
        (size p Z + size p E + size p J) := by
  have a : ∀ i j, 4*tag X Y Z 1 1 0 i j=
      X i j + Y i j + G i j + H i j - (Z i j + E i j + J i j) := by
    intro i j;unfold tag diffNet
    rcases x.net.bit i j with q|q <;> rcases y.net.bit i j with r|r <;>
      rcases z.net.bit i j with t|t <;> rw [q,r,t] <;> decide
  have v := congrArg (S L) (funext fun i => congrArg (S L) (funext (a i)))
  simp only [scale,sub,add] at v;exact v
omit h in
theorem weight101 :
    4*size p (tag X Y Z 1 0 1)=
      size p X + size p Z + size p E + size p H -
        (size p Y + size p G + size p J) := by
  have a : ∀ i j, 4*tag X Y Z 1 0 1 i j=
      X i j + Z i j + E i j + H i j - (Y i j + G i j + J i j) := by
    intro i j;unfold tag diffNet
    rcases x.net.bit i j with q|q <;> rcases y.net.bit i j with r|r <;>
      rcases z.net.bit i j with t|t <;> rw [q,r,t] <;> decide
  have v := congrArg (S L) (funext fun i => congrArg (S L) (funext (a i)))
  simp only [scale,sub,add] at v;exact v
omit h in
theorem weight011 :
    4*size p (tag X Y Z 0 1 1)=
      size p Y + size p Z + size p E + size p G -
        (size p X + size p H + size p J) := by
  have a : ∀ i j, 4*tag X Y Z 0 1 1 i j=
      Y i j + Z i j + E i j + G i j - (X i j + H i j + J i j) := by
    intro i j;unfold tag diffNet
    rcases x.net.bit i j with q|q <;> rcases y.net.bit i j with r|r <;>
      rcases z.net.bit i j with t|t <;> rw [q,r,t] <;> decide
  have v := congrArg (S L) (funext fun i => congrArg (S L) (funext (a i)))
  simp only [scale,sub,add] at v;exact v
omit h in
theorem weight111 :
    4*size p (tag X Y Z 1 1 1)=
      size p X + size p Y + size p Z + size p J -
        (size p E + size p G + size p H) := by
  have a : ∀ i j, 4*tag X Y Z 1 1 1 i j=
      X i j + Y i j + Z i j + J i j - (E i j + G i j + H i j) := by
    intro i j;unfold tag diffNet
    rcases x.net.bit i j with q|q <;> rcases y.net.bit i j with r|r <;>
      rcases z.net.bit i j with t|t <;> rw [q,r,t] <;> decide
  have v := congrArg (S L) (funext fun i => congrArg (S L) (funext (a i)))
  simp only [scale,sub,add] at v;exact v
omit h in
theorem tagBound (i j : V) :
      tag X Y Z 1 0 0 i j+
      tag X Y Z 0 1 0 i j+
      tag X Y Z 0 0 1 i j+
      tag X Y Z 1 1 0 i j+
      tag X Y Z 1 0 1 i j+
      tag X Y Z 0 1 1 i j+
      tag X Y Z 1 1 1 i j≤B i j := by
  have b := x.bound i j;have c := y.bound i j;have f := z.bound i j
  unfold tag
  rcases x.net.bit i j with q|q <;> rcases y.net.bit i j with r|r <;>
    rcases z.net.bit i j with t|t <;> simp only [q,r,t] <;> simp <;> omega
omit h in
theorem chargeLimit :
    charge p A (tag X Y Z 1 0 0)+
    charge p A (tag X Y Z 0 1 0)+
    charge p A (tag X Y Z 0 0 1)+
    charge p A (tag X Y Z 1 1 0)+
    charge p A (tag X Y Z 1 0 1)+
    charge p A (tag X Y Z 0 1 1)+
    charge p A (tag X Y Z 1 1 1)≤charge p A B := by
  have t := mono L (fun i => R i*S L (fun j =>
      tag X Y Z 1 0 0 i j+
      tag X Y Z 0 1 0 i j+
      tag X Y Z 0 0 1 i j+
      tag X Y Z 1 1 0 i j+
      tag X Y Z 1 0 1 i j+
      tag X Y Z 0 1 1 i j+
      tag X Y Z 1 1 1 i j)) (fun i => R i*D i) (by
    intro i _;apply Int.mul_le_mul_of_nonneg_left
    · exact mono L _ _ (fun j _ => tagBound x y z i j)
    unfold big;split <;> decide)
  simp only [add,Int.mul_add] at t;exact t
theorem impossible (n : p.lines.ls.length=2850) (m : faults p A≤22)
    (v₁ : 12≤size p X) (v₂ : 12≤size p Y) (v₃ : 12≤size p Z)
    (v₄ : 12≤size p E) (v₅ : 12≤size p G) (v₆ : 12≤size p H)
    (v₇ : 12≤size p J) : False := by
  have w := limit x y z
  have e100 := weight100 x y z
  have c100 := lowerCharge h x y z (a:=1) (b:=0) (c:=0) (by decide) n
    (by omega) (by omega)
  have e010 := weight010 x y z
  have c010 := lowerCharge h x y z (a:=0) (b:=1) (c:=0) (by decide) n
    (by omega) (by omega)
  have e001 := weight001 x y z
  have c001 := lowerCharge h x y z (a:=0) (b:=0) (c:=1) (by decide) n
    (by omega) (by omega)
  have e110 := weight110 x y z
  have c110 := lowerCharge h x y z (a:=1) (b:=1) (c:=0) (by decide) n
    (by omega) (by omega)
  have e101 := weight101 x y z
  have c101 := lowerCharge h x y z (a:=1) (b:=0) (c:=1) (by decide) n
    (by omega) (by omega)
  have e011 := weight011 x y z
  have c011 := lowerCharge h x y z (a:=0) (b:=1) (c:=1) (by decide) n
    (by omega) (by omega)
  have e111 := weight111 x y z
  have c111 := lowerCharge h x y z (a:=1) (b:=1) (c:=1) (by decide) n
    (by omega) (by omega)
  have := upper h n m;have := chargeLimit x y z;omega
theorem triangular (n : p.lines.ls.length=2850) (m : faults p A≤22)
    (i j k r s t : V) (e : X i j=1) (f : Y i j=0) (g : Z i j=0)
    (u : Y k r=1) (v : Z k r=0) (w : Z s t=1) : False := by
  have d := x.xorCode h y
  exact impossible h x y z n m (x.minSize h i j e) (y.minSize h k r u) (z.minSize h s t w)
    (d.minSize h i j (by unfold diffNet;rw [e,f];decide))
    ((x.xorCode h z).minSize h i j (by unfold diffNet;rw [e,g];decide))
    ((y.xorCode h z).minSize h k r (by unfold diffNet;rw [u,v];decide))
    ((d.xorCode h z).minSize h i j (by unfold diffNet;rw [e,f,g];decide))
#print axioms triangular
end Probes
namespace Probes
local notation "B" => bad p A
structure Label (p : Boundary V W) (A T : Matrix V) : Prop where
  symmetric : Sym T
  support : ∀ i j, T i j≠0 → bad p A i j=1
  balance : ∀ i, S p.lines.ls (T i)=0
def oddPart (T : Matrix V) (i j : V) := T i j%2
def quotient (T : Matrix V) (i j : V) := T i j/2
def Live (T : Matrix V) := ∃ i j, T i j≠0
namespace Label
variable {T : Matrix V} (t : Label p A T)
include t
omit h in
theorem oddRow (i : V) : deg p (oddPart T) i= -2*deg p (quotient T) i := by
  have a : ∀ j, oddPart T i j=T i j-2*quotient T i j := by
    intro j;unfold oddPart quotient;omega
  unfold deg;rw [funext a,sub,t.balance,scale];omega
theorem reduce : Code p A (oddPart T) := by
  have r : ∀ i j, oddPart T i j≤B i j := by
    intro i j;unfold oddPart
    by_cases e : T i j=0
    · have := badNonneg (p:=p) (A:=A) i j;omega
    rw [t.support i j e];omega
  refine ⟨⟨?_,?_,?_,?_⟩,?_,r⟩
  · intro i j;unfold oddPart;rw [t.symmetric i j]
  · intro i j;unfold oddPart;omega
  · intro i j;have := r i j
    rcases badBit (p:=p) (A:=A) i j with a|a
    · have := h.bitA i j;omega
    have := badEdge i j a;omega
  · intro i;exact ⟨-deg p (quotient T) i,by rw [t.oddRow];omega⟩
  obtain ⟨k,e⟩ := parity (quotient T) (by intro i j;unfold quotient;rw [t.symmetric i j])
    (by
      intro i
      have d : T i i=0 := by
        apply Classical.byContradiction;intro q
        have m := t.support i i q;simp [bad,h.zero] at m
      unfold quotient;rw [d];decide) L
  change S L (deg p (quotient T))=2*k at e
  unfold size;rw [funext t.oddRow,scale,e];exact ⟨-k,by omega⟩
omit h in
theorem halve (e : ∀ i j, oddPart T i j=0) : Label p A (quotient T) := by
  refine ⟨?_,?_,?_⟩
  · intro i j;unfold quotient;rw [t.symmetric i j]
  · intro i j a;apply t.support;unfold quotient at a;omega
  intro i;have r := t.oddRow i
  unfold deg at r;rw [show oddPart T i=(fun _ => 0) from funext (e i),constant,Int.mul_zero] at r
  omega
omit t in
theorem descend (k : Nat) (T : Matrix V) (t : Label p A T) (i j : V)
    (a : T i j≠0) (u : (T i j).natAbs≤k) :
    ∃ X, Code p A X ∧ (∃ v w, X v w=1) ∧ ∀ v w, T v w=0 → X v w=0 := by
  induction k generalizing T with
  | zero => omega
  | succ k ih =>
    by_cases s : ∃ v w, oddPart T v w=1
    · refine ⟨_,t.reduce h,s,?_⟩
      intro v w e;unfold oddPart;rw [e];decide
    have e : ∀ v w, oddPart T v w=0 := by
      intro v w;exact ((t.reduce h).net.bit v w).resolve_right (fun q => s ⟨v,w,q⟩)
    have z := e i j;unfold oddPart at z
    obtain ⟨X,b,c,f⟩ := ih (quotient T) (t.halve e)
      (by unfold quotient;omega) (by unfold quotient;omega)
    exact ⟨X,b,c,fun v w r => f v w (by unfold quotient;rw [r];decide)⟩
theorem normalize (u : Live T) :
    ∃ X, Code p A X ∧ (∃ v w, X v w=1) ∧ ∀ v w, T v w=0 → X v w=0 := by
  obtain ⟨i,j,a⟩ := u;exact descend h _ T t i j a (Nat.le_refl _)
omit h in
theorem subtract {Q : Matrix V} (q : Label p A Q) :
    Label p A (fun i j => T i j-Q i j) := by
  refine ⟨?_,?_,?_⟩
  · intro i j;dsimp only;rw [t.symmetric i j,q.symmetric i j]
  · intro i j a;by_cases d : T i j=0
    · exact q.support i j (by omega)
    exact t.support i j d
  intro i;rw [sub,t.balance,q.balance];decide
end Label
def Detect (p : Boundary V W) (A : Matrix V) (i j k r : V) :=
  ∀ T, Label p A T → T i j=0 → T k r=0 → ∀ a b, T a b=0
theorem probes (n : p.lines.ls.length=2850) (m : faults p A≤22)
    (e : 0<faults p A) :
    ∃ i j k r, B i j=1 ∧ B k r=1 ∧ Detect p A i j k r := by
  obtain ⟨a,b,d⟩ := nonempty (p:=p) (X:=B) badBit e
  obtain ⟨w,l⟩ := witness a b d
  have t : Label p A (flow p A w) :=
    ⟨sym h w,fun i j v => (link h w i j v).2,balanced h w n⟩
  obtain ⟨X,x,⟨i,j,u⟩,_⟩ := t.normalize h ⟨a,b,l⟩
  have f : B i j=1 := by have := x.bound i j;have := badBit (p:=p) (A:=A) i j;omega
  by_cases q : ∃ T, Label p A T ∧ T i j=0 ∧ Live T
  · obtain ⟨T,t,s,g⟩ := q
    obtain ⟨Y,y,⟨k,r,v⟩,o⟩ := t.normalize h g
    have c : B k r=1 := by have := y.bound k r;have := badBit (p:=p) (A:=A) k r;omega
    refine ⟨i,j,k,r,f,c,?_⟩
    intro Q d₀ d₁ d₂ a b;apply Classical.byContradiction;intro h₀
    obtain ⟨Z,z,⟨s₁,s₂,p₀⟩,g₀⟩ := d₀.normalize h ⟨a,b,h₀⟩
    exact triangular h x y z n m i j k r s₁ s₂ u (o i j s) (g₀ i j d₁) v (g₀ k r d₂) p₀
  refine ⟨i,j,i,j,f,f,?_⟩
  intro T t s _ a b;apply Classical.byContradiction;intro r
  exact q ⟨T,t,s,a,b,r⟩
omit h in
theorem injective {i j k r : V} (d : Detect p A i j k r) {T Q : Matrix V}
    (t : Label p A T) (q : Label p A Q) (u : T i j=Q i j) (v : T k r=Q k r) : T=Q := by
  funext a b
  have m := d _ (t.subtract q) (by change T i j-Q i j=0;omega) (by change T k r-Q k r=0;omega) a b
  change T a b-Q a b=0 at m;omega
theorem pointLabel (n : p.lines.ls.length=2850) (w : W) : Label p A (flow p A w) :=
  ⟨sym h w,fun i j v => (link h w i j v).2,balanced h w n⟩
theorem recovery (n : p.lines.ls.length=2850) (m : faults p A≤22) (e : 0<faults p A) :
    ∃ i j k r, B i j=1 ∧ B k r=1 ∧
      ∀ w q, defect p i j w=defect p i j q → defect p k r w=defect p k r q →
        flow p A w=flow p A q := by
  obtain ⟨i,j,k,r,a,b,d⟩ := probes h n m e
  refine ⟨i,j,k,r,a,b,?_⟩;intro w q u v
  exact injective d (pointLabel h n w) (pointLabel h n q) (by unfold flow;rw [u]) (by unfold flow;rw [v])
omit h in
theorem times {T : Matrix V} (t : Label p A T) (c : Int) :
    Label p A (fun i j => c*T i j) := by
  refine ⟨?_,?_,?_⟩
  · intro i j;dsimp only;rw [t.symmetric i j]
  · intro i j a;apply t.support;intro e;rw [e,Int.mul_zero] at a;contradiction
  intro i;rw [scale,t.balance,Int.mul_zero]
def det (T Q : Matrix V) (i j k r : V) := T i j*Q k r-Q i j*T k r
omit h in
theorem cancel (a b c d e f : Int) :
    (a*d-b*c)*e-(e*d-b*f)*a-(a*f-e*c)*b=0 ∧
    (a*d-b*c)*f-(e*d-b*f)*c-(a*f-e*c)*d=0 := by
  simp only [Int.sub_mul]
  rw [show a*d*e=e*d*a by ac_rfl,show b*c*e=e*c*b by ac_rfl,
    show b*f*a=a*f*b by ac_rfl,show a*d*f=a*f*d by ac_rfl,
    show b*c*f=b*f*c by ac_rfl,show e*d*c=e*c*d by ac_rfl];omega
omit h in
theorem formula {i j k r : V} (d : Detect p A i j k r) {T Q H : Matrix V}
    (t : Label p A T) (q : Label p A Q) (l : Label p A H) (a b : V) :
    det T Q i j k r*H a b=det H Q i j k r*T a b+det T H i j k r*Q a b := by
  have z := cancel (T i j) (Q i j) (T k r) (Q k r) (H i j) (H k r)
  have s := d _ (((times l (det T Q i j k r)).subtract
    (times t (det H Q i j k r))).subtract (times q (det T H i j k r))) z.1 z.2 a b
  change det T Q i j k r*H a b-det H Q i j k r*T a b-det T H i j k r*Q a b=0 at s
  omega
omit h in
theorem oneProbe {i j k r : V} (d : Detect p A i j k r) {T Q : Matrix V}
    (t : Label p A T) (q : Label p A Q) (e : det T Q i j k r=0) (a b : V) :
    T i j*Q a b=Q i j*T a b := by
  have s := d _ ((times q (T i j)).subtract (times t (Q i j)))
    (show T i j*Q i j-Q i j*T i j=0 by rw [Int.mul_comm,Int.sub_self]) e a b
  change T i j*Q a b-Q i j*T a b=0 at s;omega
theorem reconstruction (n : p.lines.ls.length=2850) (m : faults p A≤22)
    (e : 0<faults p A) :
    ∃ i j k r, B i j=1 ∧ B k r=1 ∧ Detect p A i j k r ∧
      ((∃ w, flow p A w i j≠0 ∧ ∀ q a b,
        flow p A w i j*flow p A q a b=flow p A q i j*flow p A w a b) ∨
      (∃ w v, det (flow p A w) (flow p A v) i j k r≠0 ∧ ∀ q a b,
        det (flow p A w) (flow p A v) i j k r*flow p A q a b=
        det (flow p A q) (flow p A v) i j k r*flow p A w a b+
        det (flow p A w) (flow p A q) i j k r*flow p A v a b)) := by
  obtain ⟨i,j,k,r,a,b,d⟩ := probes h n m e
  obtain ⟨w,g⟩ := witness i j a
  refine ⟨i,j,k,r,a,b,d,?_⟩
  by_cases t : ∃ v, det (flow p A w) (flow p A v) i j k r≠0
  · obtain ⟨v,u⟩ := t
    exact Or.inr ⟨w,v,u,fun q => formula d (pointLabel h n w) (pointLabel h n v) (pointLabel h n q)⟩
  exact Or.inl ⟨w,g,fun q => oneProbe d (pointLabel h n w) (pointLabel h n q)
    (Classical.byContradiction fun l => t ⟨q,l⟩)⟩
#print axioms probes
#print axioms recovery
#print axioms reconstruction
namespace Sharp
omit h
abbrev Old := Fin 4
abbrev New := Fin 6
abbrev Node := Sum Old New
def nodes : List Node := (List.finRange 4).map Sum.inl ++ (List.finRange 6).map Sum.inr
def ends : New → Old × Old
  | 0 => (0,1)
  | 1 => (0,2)
  | 2 => (0,3)
  | 3 => (1,2)
  | 4 => (1,3)
  | 5 => (2,3)
def signAt (i : Old) (e : New) : Int :=
  if i=(ends e).1 then 1 else if i=(ends e).2 then -1 else 0
def inc (i : Old) (e : New) : Int := if signAt i e=0 then 0 else 1
def graph : Matrix Node
  | .inl i, .inr e => inc i e
  | .inr e, .inl i => inc i e
  | _, _ => 0
def lift (v : New → Int) : Matrix Node
  | .inl i, .inr e => signAt i e*v e
  | .inr e, .inl i => signAt i e*v e
  | _, _ => 0
def vec (a b c : Int) : New → Int
  | 0 => a
  | 1 => b
  | 2 => -a-b
  | 3 => c
  | 4 => a-c
  | 5 => b+c
def ix : Node → Node → New
  | .inl _, .inr e => e
  | .inr e, .inl _ => e
  | _, _ => 0
def labels (u : Fin 7) : New → Int :=
  match u with
  | 0 => vec 1 (-1) 1
  | 1 => vec 1 0 0
  | 2 => vec 0 1 0
  | 3 => vec 0 0 1
  | 4 => vec 1 0 1
  | 5 => vec 1 (-1) 0
  | 6 => vec 0 1 (-1)
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
theorem basic : nodes.Nodup ∧ nodes.length=10 ∧
    S nodes (fun i => S nodes (graph i))=24 := by decide
theorem allNodes (i : Node) : i∈nodes := by
  cases i <;> simp [nodes] <;> exact List.mem_ofFn.mpr ⟨_,rfl⟩
theorem simple (i j : Node) : graph i j=graph j i ∧ graph i i=0 ∧
    (graph i j=0 ∨ graph i j=1) := by
  cases i <;> cases j <;> simp [graph,inc] <;> exact Classical.em _
def short (i j : Node) := S nodes (fun k => graph i k*graph j k)+graph i j
theorem girth (i j : Node) (r : i≠j) : short i j≤1 := by
  cases i with
  | inl a =>
    cases j with
    | inl b => exact (by decide : ∀ i j : Old, i≠j → short (.inl i) (.inl j)≤1) a b (by intro e;apply r;rw [e])
    | inr b => exact (by decide : ∀ i : Old, ∀ j : New, short (.inl i) (.inr j)≤1) a b
  | inr a =>
    cases j with
    | inl b => exact (by decide : ∀ i : New, ∀ j : Old, short (.inr i) (.inl j)≤1) a b
    | inr b => exact (by decide : ∀ i j : New, i≠j → short (.inr i) (.inr j)≤1) a b (by intro e;apply r;rw [e])
theorem rows (t : Fin 7) (i : Node) : S nodes (lift (labels t) i)=0 := by
  cases i with
  | inl a => exact (by decide : ∀ u : Fin 7, ∀ i : Old, S nodes (lift (labels u) (.inl i))=0) t a
  | inr b => exact (by decide : ∀ u : Fin 7, ∀ i : New, S nodes (lift (labels u) (.inr i))=0) t b
theorem avoid (e f : New) : ∃ t : Fin 7, labels t e=0 ∧ labels t f=0 :=
  by
    apply Classical.byContradiction;intro v
    exact (by decide : ∀ i j : New, ¬∀ t : Fin 7, ¬(labels t i=0 ∧ labels t j=0)) e f
      (fun t r => v ⟨t,r⟩)
theorem live (t : Fin 7) : Live (lift (labels t)) := by
  apply Classical.byContradiction;intro v
  exact (by decide : ∀ u : Fin 7, ¬∀ i : Old, ∀ j : New,
    lift (labels u) (.inl i) (.inr j)=0) t
    (fun i j => Classical.byContradiction (fun r => v ⟨.inl i,.inr j,r⟩))
theorem zeroAt (v : New → Int) (i j : Node) (a : v (ix i j)=0) : lift v i j=0 := by
  cases i <;> cases j <;> simp [ix,lift] at * <;> simp [a]
theorem obstruction (i j k r : Node) :
    ∃ T : Matrix Node, Sym T ∧ (∀ a b, T a b≠0 → graph a b=1) ∧
      (∀ a, S nodes (T a)=0) ∧ Live T ∧ T i j=0 ∧ T k r=0 := by
  obtain ⟨t,u,v⟩ := avoid (ix i j) (ix k r)
  refine ⟨lift (labels t),?_,?_,rows t,live t,zeroAt _ _ _ u,zeroAt _ _ _ v⟩
  · intro a b;cases a <;> cases b <;> rfl
  intro a b;cases a <;> cases b <;> simp [lift,graph,inc] <;>
    intro e f <;> exact e
#print axioms basic
#print axioms allNodes
#print axioms simple
#print axioms girth
#print axioms obstruction
end Sharp
end Probes
end Circuit
end Grid
end
end Residue
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Residue
noncomputable section
namespace Grid
open Boundary
open scoped Classical
variable {V W : Type} {p : Boundary V W} {A : Matrix V} (h : p.Full A)
include h
local notation "K" => meet p
local notation "L" => p.lines.ls

namespace Circuit
open Flux Nine
namespace Sparse
structure Frame (p : Boundary V W) (A : Matrix V) where
  mat : Matrix V
  bit : ∀ i j, mat i j=0 ∨ mat i j=1
  sy : Sym mat
  subA : ∀ i j, mat i j≤A i j
  floorD : ∀ i, deg p mat i=0 ∨ 2≤deg p mat i
variable (g : Frame p A)
local notation "B" => g.mat
local notation "d" => deg p B
local notation "U" => used p B
local notation "N" => S L U
omit h in
theorem posB (i j : V) : 0≤B i j := by have := g.bit i j;omega
theorem diagB (i : V) : B i i=0 := by have := g.subA i i;rw [h.zero] at this;have := g.bit i i;omega
theorem evenB : ∃ k, size p B=2*k := parity B g.sy (diagB h g) L
omit h in
theorem usedBit (i : V) : U i=0 ∨ U i=1 := by unfold used;split <;> simp
omit h in
theorem uses (i j : V) (a : B i j=1) : U i=1 := by
  have := term L (B i) (fun k _ => posB g i k) j (p.lines.all j)
  unfold used deg;exact if_pos (by omega)
theorem paths (i k : V) :
    S L (fun j => B i j*B k j)≤U i*U k-B i k+eqI i k*(d i-U i) := by
  by_cases e : i=k
  · subst k
    have t : ∀ j, B i j*B i j=B i j := by
      intro j;rcases g.bit i j with r|r <;> rw [r] <;> decide
    rw [funext t,show eqI i i=1 from if_pos rfl,diagB h g i]
    change d i≤_
    rcases usedBit g i with r|r <;> rw [r] <;> omega
  rw [show eqI i k=0 from if_neg e,Int.zero_mul,Int.add_zero]
  by_cases a : U i=1
  · by_cases c : U k=1
    · rw [a,c]
      have m := g.subA
      have t := mono L (fun j => B i j*B k j) (fun j => A i j*A k j)
        (fun j _ => Int.mul_le_mul (m i j) (m k j) (posB g k j) (by have := h.bitA i j;omega))
      have z := h.path i k;change _+_+K i k=_ at z;rw [show eqI i k=0 from if_neg e] at z
      have := meetPos (p:=p) i k;have := m i k;omega
    have t : ∀ j, B k j=0 := fun j => (g.bit k j).resolve_right (fun r => c (uses g k j r))
    have v := (usedBit g k).resolve_right c
    simp only [g.sy i k,t,v,Int.mul_zero,constant];omega
  have t : ∀ j, B i j=0 := fun j => (g.bit i j).resolve_right (fun r => a (uses g i j r))
  have v := (usedBit g i).resolve_right a
  simp only [t,v,Int.zero_mul,constant,Int.mul_zero];omega
theorem squareBound : S L (fun i => d i*d i)≤N*N-N := by
  have t := mono L _ _ (fun i _ => mono L _ _ (fun k _ => paths h g i k))
  have a : ∀ i, S L (fun k => S L (fun j => B i j*B k j))=S L (fun j => B i j*d j) := by
    intro i;rw [swap];congr 1;funext j
    rw [scale,show (fun k => B k j)=B j from funext (fun k => g.sy k j)];rfl
  have v : ∀ i, S L (fun k => U i*U k-B i k+eqI i k*(d i-U i))=U i*N-U i := by
    intro i;rw [add,sub,scale,delta p.lines i (fun _ => d i-U i)]
    change U i*N-d i+(d i-U i)=_;omega
  simp only [a,v] at t;rw [sub,right,swap] at t
  have s : ∀ j, S L (fun i => B i j*d j)=d j*d j := by
    intro j;rw [right,show (fun i => B i j)=B j from funext (fun i => g.sy i j)];rfl
  rw [funext s] at t;exact t
structure Code (p : Boundary V W) {A : Matrix V} (g : Frame p A) (X : Matrix V) : Prop where
  net : EvenNet p A X
  mult : ∃ k, size p X=4*k
  bound : ∀ i j, X i j≤g.mat i j
namespace Code
variable {g} {X Y : Matrix V} (b : Code p g X) (c : Code p g Y)
include b
theorem minSize (i j : V) (a : X i j=1) : 12≤size p X := by
  have := b.net.minimum h i j a;obtain ⟨k,e⟩ := b.mult;omega
include c
theorem xorCode : Code p g (diffNet X Y) := by
  refine ⟨b.net.difference c.net,?_,?_⟩
  · obtain ⟨k,e⟩ := b.mult;obtain ⟨l,r⟩ := c.mult
    obtain ⟨j,z⟩ := intersectionEven h b.net c.net
    rw [differenceSize];exact ⟨k+l-j,by omega⟩
  intro i j;have := b.bound i j;have := c.bound i j
  unfold diffNet;rcases b.net.bit i j with r|r <;> rcases c.net.bit i j with s|s <;>
    rw [r,s] <;> omega
end Code
def big (p : Boundary V W) {A : Matrix V} (g : Frame p A) (i : V) : Int := if deg p (g.mat) i≥3 then 1 else 0
local notation "R" => big p g
local notation "D" => deg p B
def charge (p : Boundary V W) {A : Matrix V} (g : Frame p A) (X : Matrix V) := S p.lines.ls (fun i => big p g i*deg p X i)
theorem upper (_n : p.lines.ls.length=2850) (m : size p B≤22) :
    charge p g B≤12 := by
  have e : S L D≤22 := m
  have a : ∀ i, 5*D i-6*U i≤D i*D i := by
    intro i;rcases g.floorD i with r|r
    · unfold used;rw [r];decide
    rw [show U i=1 from if_pos (by omega)]
    by_cases t : D i=2
    · rw [t];decide
    have := Int.mul_nonneg (show 0≤D i-2 by omega) (show 0≤D i-3 by omega)
    simp only [Int.mul_sub,Int.sub_mul] at this;omega
  have k := mono L _ _ (fun i _ => a i);rw [sub,scale,scale] at k
  have z := squareBound h g
  have y : S L D-2*N≤4 := by
    apply Classical.byContradiction;intro r
    obtain ⟨j,t⟩ := evenB h g;change S L D=2*j at t
    have dd : 0≤N := nn L _ (fun i _ => by have := usedBit g i;omega)
    have u : N≤8 := by omega
    have := Int.mul_le_mul_of_nonneg_right u dd;omega
  have x := mono L (fun i => R i*D i) (fun i => 3*(D i-2*U i)) (by
    intro i _;dsimp only;have := g.floorD i;unfold big used;split <;> split <;> omega)
  rw [scale,sub,scale] at x;unfold charge;omega
def tag (X Y Z : Matrix V) (a b c : Int) (i j : V) : Int :=
  if X i j=a ∧ Y i j=b ∧ Z i j=c then 1 else 0
def Bit (a : Int) := a=0 ∨ a=1
variable {g} {X Y Z : Matrix V} (x : Code p g X) (y : Code p g Y) (z : Code p g Z)
include x y z
variable {a b c : Int} (l : a≠0 ∨ b≠0 ∨ c≠0)
local notation "M" => tag X Y Z a b c
omit h x y z in
theorem tagBit (i j : V) : M i j=0 ∨ M i j=1 := by unfold tag;split <;> simp
omit h in
theorem tagSym : Sym M := by
  intro i j;unfold tag;rw [x.net.sy,y.net.sy,z.net.sy]
include l
omit h in
theorem below (i j : V) : M i j≤B i j := by
  have := x.bound i j;have := y.bound i j;have := z.bound i j
  have := x.net.bit i j;have := y.net.bit i j;have := z.net.bit i j
  unfold tag;split <;> omega
omit h in
theorem evenSmall (_n : p.lines.ls.length=2850) (i : V) (r : R i=0) :
    ∃ k, deg p M i=2*k := by
  have u : D i=0 ∨ D i=2 := by
    have := g.floorD i;unfold big at r;split at r <;> omega
  by_cases e : ∃ j, M i j=1
  · obtain ⟨j,k⟩ := e
    have v := below x y z l i j
    have w := term L (B i) (fun t _ => posB g i t) j (p.lines.all j)
    change B i j≤D i at w
    have t : D i=2 := by omega
    have same : ∀ T, Code p g T → ∀ s, B i s=1 → T i s=T i j := by
      intro T q s f
      obtain ⟨gg,hg⟩ := q.net.even i
      have m := mono L _ _ (fun dd _ => q.bound i dd)
      change deg p T i≤D i at m
      have o := term L (T i) (fun dd _ => by have := q.net.bit i dd;omega) j (p.lines.all j)
      have p₁ := term L (T i) (fun dd _ => by have := q.net.bit i dd;omega) s (p.lines.all s)
      change T i j≤deg p T i at o;change T i s≤deg p T i at p₁
      by_cases r₁ : deg p T i=2
      · have := g.bit i j;rw [extSum p.lines (T i) (B i) (q.bound i) (r₁.trans t.symm),f];omega
      have := q.net.bit i j;have := q.net.bit i s;omega
    have dd : M i=B i := by
      funext s
      rcases g.bit i s with f|f
      · have := below x y z l i s;have := tagBit (X:=X) (Y:=Y) (Z:=Z) (a:=a) (b:=b) (c:=c) i s;omega
      unfold tag at k ⊢;rw [same X x s f,same Y y s f,same Z z s f,k,f]
    exact ⟨1,by unfold deg;rw [dd];exact t⟩
  have t : M i=fun _ => 0 := funext fun j => (tagBit i j).resolve_right (fun u => e ⟨j,u⟩)
  exact ⟨0,by unfold deg;rw [t,constant,Int.mul_zero];decide⟩
theorem lowerCharge (n : p.lines.ls.length=2850) (u : 0<size p M) (v : size p M<10) :
    2≤charge p g M := by
  have w : ∀ i, ∃ k, deg p M i=R i*deg p M i+2*k := by
    intro i;by_cases t : R i=0
    · obtain ⟨k,e⟩ := evenSmall x y z l n i t
      exact ⟨k,by rw [t,Int.zero_mul,Int.zero_add,e]⟩
    exact ⟨0,by have r : R i=1 := by unfold big at t ⊢;split <;> split at t <;> first | contradiction | rfl
                rw [r,Int.one_mul];omega⟩
  let f := fun i => Classical.choose (w i)
  have e : ∀ i, deg p M i=R i*deg p M i+2*f i := fun i => Classical.choose_spec (w i)
  have k := congrArg (S L) (funext e);rw [add,scale] at k
  change size p M=charge p g M+2*S L f at k
  have s : Sym M := tagSym x y z
  obtain ⟨j,r⟩ := parity M s (by
    intro i;have := below x y z l i i;have := tagBit (X:=X) (Y:=Y) (Z:=Z) (a:=a) (b:=b) (c:=c) i i
    have t : B i i=0 := diagB h g i
    omega) L
  change size p M=2*j at r
  have gg : ∀ i, 0≤R i*deg p M i := by
    intro i;apply Int.mul_nonneg
    · unfold big;split <;> decide
    apply nn;intro q _;have := tagBit (X:=X) (Y:=Y) (Z:=Z) (a:=a) (b:=b) (c:=c) i q;omega
  have a₀ : 0≤charge p g M := nn L _ (fun i _ => gg i)
  apply Classical.byContradiction;intro o
  have eq : charge p g M=0 := by omega
  have t : EvenNet p A M := by
    refine ⟨s,tagBit,?_,?_⟩
    · intro i q;apply Int.le_trans (below x y z l i q)
      rcases g.bit i q with m|m
      · have := h.bitA i q;omega
      have := g.subA i q;omega
    intro i
    have y₁ := term L _ (fun j _ => gg j) i (p.lines.all i)
    change R i*deg p M i≤charge p g M at y₁
    exact ⟨f i,by have := e i;have := gg i;omega⟩
  obtain ⟨i,q,r⟩ := nonempty t.bit u
  have := t.minimum h i q r;omega
omit l

local notation "E" => diffNet X Y
local notation "G" => diffNet X Z
local notation "H" => diffNet Y Z
local notation "J" => diffNet (diffNet X Y) Z
def sum7 (X Y Z : Matrix V) (i j : V) :=
  X i j+Y i j+Z i j+diffNet X Y i j+diffNet X Z i j+
    diffNet Y Z i j+diffNet (diffNet X Y) Z i j
omit h in
theorem sumLimit (i j : V) : sum7 X Y Z i j≤4*B i j := by
  have b := x.bound i j;have c := y.bound i j;have f := z.bound i j
  unfold sum7 diffNet
  rcases x.net.bit i j with q|q <;> rcases y.net.bit i j with r|r <;>
    rcases z.net.bit i j with t|t <;> rw [q,r,t] <;> omega
omit h in
theorem limit :
    size p X+size p Y+size p Z+size p E+size p G+size p H+size p J≤4*size p B := by
  have t := sizeLe (p:=p) (X:=sum7 X Y Z) (Y:=fun i j => 4*B i j) (sumLimit x y z)
  unfold size deg sum7 at t;simp only [add,scale] at t;exact t
omit h in
theorem weight100 :
    4*size p (tag X Y Z 1 0 0)=
      size p X + size p E + size p G + size p J -
        (size p Y + size p Z + size p H) := by
  have a : ∀ i j, 4*tag X Y Z 1 0 0 i j=
      X i j + E i j + G i j + J i j - (Y i j + Z i j + H i j) := by
    intro i j;unfold tag diffNet
    rcases x.net.bit i j with q|q <;> rcases y.net.bit i j with r|r <;>
      rcases z.net.bit i j with t|t <;> rw [q,r,t] <;> decide
  have v := congrArg (S L) (funext fun i => congrArg (S L) (funext (a i)))
  simp only [scale,sub,add] at v;exact v
omit h in
theorem weight010 :
    4*size p (tag X Y Z 0 1 0)=
      size p Y + size p E + size p H + size p J -
        (size p X + size p Z + size p G) := by
  have a : ∀ i j, 4*tag X Y Z 0 1 0 i j=
      Y i j + E i j + H i j + J i j - (X i j + Z i j + G i j) := by
    intro i j;unfold tag diffNet
    rcases x.net.bit i j with q|q <;> rcases y.net.bit i j with r|r <;>
      rcases z.net.bit i j with t|t <;> rw [q,r,t] <;> decide
  have v := congrArg (S L) (funext fun i => congrArg (S L) (funext (a i)))
  simp only [scale,sub,add] at v;exact v
omit h in
theorem weight001 :
    4*size p (tag X Y Z 0 0 1)=
      size p Z + size p G + size p H + size p J -
        (size p X + size p Y + size p E) := by
  have a : ∀ i j, 4*tag X Y Z 0 0 1 i j=
      Z i j + G i j + H i j + J i j - (X i j + Y i j + E i j) := by
    intro i j;unfold tag diffNet
    rcases x.net.bit i j with q|q <;> rcases y.net.bit i j with r|r <;>
      rcases z.net.bit i j with t|t <;> rw [q,r,t] <;> decide
  have v := congrArg (S L) (funext fun i => congrArg (S L) (funext (a i)))
  simp only [scale,sub,add] at v;exact v
omit h in
theorem weight110 :
    4*size p (tag X Y Z 1 1 0)=
      size p X + size p Y + size p G + size p H -
        (size p Z + size p E + size p J) := by
  have a : ∀ i j, 4*tag X Y Z 1 1 0 i j=
      X i j + Y i j + G i j + H i j - (Z i j + E i j + J i j) := by
    intro i j;unfold tag diffNet
    rcases x.net.bit i j with q|q <;> rcases y.net.bit i j with r|r <;>
      rcases z.net.bit i j with t|t <;> rw [q,r,t] <;> decide
  have v := congrArg (S L) (funext fun i => congrArg (S L) (funext (a i)))
  simp only [scale,sub,add] at v;exact v
omit h in
theorem weight101 :
    4*size p (tag X Y Z 1 0 1)=
      size p X + size p Z + size p E + size p H -
        (size p Y + size p G + size p J) := by
  have a : ∀ i j, 4*tag X Y Z 1 0 1 i j=
      X i j + Z i j + E i j + H i j - (Y i j + G i j + J i j) := by
    intro i j;unfold tag diffNet
    rcases x.net.bit i j with q|q <;> rcases y.net.bit i j with r|r <;>
      rcases z.net.bit i j with t|t <;> rw [q,r,t] <;> decide
  have v := congrArg (S L) (funext fun i => congrArg (S L) (funext (a i)))
  simp only [scale,sub,add] at v;exact v
omit h in
theorem weight011 :
    4*size p (tag X Y Z 0 1 1)=
      size p Y + size p Z + size p E + size p G -
        (size p X + size p H + size p J) := by
  have a : ∀ i j, 4*tag X Y Z 0 1 1 i j=
      Y i j + Z i j + E i j + G i j - (X i j + H i j + J i j) := by
    intro i j;unfold tag diffNet
    rcases x.net.bit i j with q|q <;> rcases y.net.bit i j with r|r <;>
      rcases z.net.bit i j with t|t <;> rw [q,r,t] <;> decide
  have v := congrArg (S L) (funext fun i => congrArg (S L) (funext (a i)))
  simp only [scale,sub,add] at v;exact v
omit h in
theorem weight111 :
    4*size p (tag X Y Z 1 1 1)=
      size p X + size p Y + size p Z + size p J -
        (size p E + size p G + size p H) := by
  have a : ∀ i j, 4*tag X Y Z 1 1 1 i j=
      X i j + Y i j + Z i j + J i j - (E i j + G i j + H i j) := by
    intro i j;unfold tag diffNet
    rcases x.net.bit i j with q|q <;> rcases y.net.bit i j with r|r <;>
      rcases z.net.bit i j with t|t <;> rw [q,r,t] <;> decide
  have v := congrArg (S L) (funext fun i => congrArg (S L) (funext (a i)))
  simp only [scale,sub,add] at v;exact v
omit h in
theorem tagBound (i j : V) :
      tag X Y Z 1 0 0 i j+
      tag X Y Z 0 1 0 i j+
      tag X Y Z 0 0 1 i j+
      tag X Y Z 1 1 0 i j+
      tag X Y Z 1 0 1 i j+
      tag X Y Z 0 1 1 i j+
      tag X Y Z 1 1 1 i j≤B i j := by
  have b := x.bound i j;have c := y.bound i j;have f := z.bound i j
  unfold tag
  rcases x.net.bit i j with q|q <;> rcases y.net.bit i j with r|r <;>
    rcases z.net.bit i j with t|t <;> simp only [q,r,t] <;> simp <;> omega
omit h in
theorem chargeLimit :
    charge p g (tag X Y Z 1 0 0)+
    charge p g (tag X Y Z 0 1 0)+
    charge p g (tag X Y Z 0 0 1)+
    charge p g (tag X Y Z 1 1 0)+
    charge p g (tag X Y Z 1 0 1)+
    charge p g (tag X Y Z 0 1 1)+
    charge p g (tag X Y Z 1 1 1)≤charge p g B := by
  have t := mono L (fun i => R i*S L (fun j =>
      tag X Y Z 1 0 0 i j+
      tag X Y Z 0 1 0 i j+
      tag X Y Z 0 0 1 i j+
      tag X Y Z 1 1 0 i j+
      tag X Y Z 1 0 1 i j+
      tag X Y Z 0 1 1 i j+
      tag X Y Z 1 1 1 i j)) (fun i => R i*D i) (by
    intro i _;apply Int.mul_le_mul_of_nonneg_left
    · exact mono L _ _ (fun j _ => tagBound x y z i j)
    unfold big;split <;> decide)
  simp only [add,Int.mul_add] at t;exact t
theorem impossible (n : p.lines.ls.length=2850) (m : size p B≤22)
    (v₁ : 12≤size p X) (v₂ : 12≤size p Y) (v₃ : 12≤size p Z)
    (v₄ : 12≤size p E) (v₅ : 12≤size p G) (v₆ : 12≤size p H)
    (v₇ : 12≤size p J) : False := by
  have w := limit x y z
  have e100 := weight100 x y z
  have c100 := lowerCharge h x y z (a:=1) (b:=0) (c:=0) (by decide) n
    (by omega) (by omega)
  have e010 := weight010 x y z
  have c010 := lowerCharge h x y z (a:=0) (b:=1) (c:=0) (by decide) n
    (by omega) (by omega)
  have e001 := weight001 x y z
  have c001 := lowerCharge h x y z (a:=0) (b:=0) (c:=1) (by decide) n
    (by omega) (by omega)
  have e110 := weight110 x y z
  have c110 := lowerCharge h x y z (a:=1) (b:=1) (c:=0) (by decide) n
    (by omega) (by omega)
  have e101 := weight101 x y z
  have c101 := lowerCharge h x y z (a:=1) (b:=0) (c:=1) (by decide) n
    (by omega) (by omega)
  have e011 := weight011 x y z
  have c011 := lowerCharge h x y z (a:=0) (b:=1) (c:=1) (by decide) n
    (by omega) (by omega)
  have e111 := weight111 x y z
  have c111 := lowerCharge h x y z (a:=1) (b:=1) (c:=1) (by decide) n
    (by omega) (by omega)
  have := upper h g n m;have := chargeLimit x y z;omega
theorem triangular (n : p.lines.ls.length=2850) (m : size p B≤22)
    (i j k r s t : V) (e : X i j=1) (f : Y i j=0) (gg : Z i j=0)
    (u : Y k r=1) (v : Z k r=0) (w : Z s t=1) : False := by
  have dd := x.xorCode h y
  exact impossible h x y z n m (x.minSize h i j e) (y.minSize h k r u) (z.minSize h s t w)
    (dd.minSize h i j (by unfold diffNet;rw [e,f];decide))
    ((x.xorCode h z).minSize h i j (by unfold diffNet;rw [e,gg];decide))
    ((y.xorCode h z).minSize h k r (by unfold diffNet;rw [u,v];decide))
    ((dd.xorCode h z).minSize h i j (by unfold diffNet;rw [e,f,gg];decide))

#print axioms triangular
end Sparse
end Circuit
end Grid
end
end Residue
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Residue
noncomputable section
namespace Grid
open Boundary
open scoped Classical
variable {V W : Type} {p : Boundary V W} {A : Matrix V} (h : p.Full A)
include h
local notation "K" => meet p
local notation "L" => p.lines.ls

namespace Circuit
open Flux Nine
namespace Sparse
local notation "B" => bad p A
def original (n : p.lines.ls.length=2850) : Frame p A where
  mat := B
  bit := badBit
  sy := badSym h
  subA := by
    intro i j;rcases badBit (p:=p) (A:=A) i j with a|a
    · have := h.bitA i j;omega
    have := badEdge i j a;omega
  floorD := Probes.floorDeg h n
theorem low (g : Frame p A) (a : 0<size p g.mat) (m : size p g.mat≤26) :
    ∃ i, deg p g.mat i=2 := by
  apply Classical.byContradiction;intro r
  let D := deg p g.mat
  let U := used p g.mat
  have w : ∀ i, 3*U i≤D i ∧ 3*D i≤D i*D i := by
    intro i
    have f : D i=0 ∨ 3≤D i := by
      have q := g.floorD i;have l : deg p g.mat i≠2 := fun u => r ⟨i,u⟩
      unfold D;omega
    change 3*(if D i>0 then (1:Int) else 0)≤D i ∧ _
    rcases f with e|e
    · rw [e];decide
    have := Int.mul_le_mul_of_nonneg_right e (show 0≤D i by omega)
    split <;> omega
  have y := mono L _ _ (fun i _ => (w i).1)
  have z := mono L _ _ (fun i _ => (w i).2)
  rw [scale] at y z
  change 0<S L D at a;change S L D≤26 at m
  have k : S L U≤8 := by omega
  have t : 0≤S L U := nn L _ (fun i _ => by unfold U used;split <;> decide)
  have := Int.mul_le_mul_of_nonneg_right k t
  have l : S L (fun i => D i*D i)≤S L U*S L U-S L U := squareBound h g
  omega
def remat (p : Boundary V W) (A : Matrix V) (i j s t : V) : Int :=
  if ∃ X, Probes.Code p A X ∧ X i j=0 ∧ X s t=1 then 1 else 0
variable (i j : V)
local notation "F" => remat p A i j
omit h in
theorem rbit (s t : V) : F s t=0 ∨ F s t=1 := by unfold remat;split <;> simp
omit h in
theorem rbound (s t : V) : F s t≤B s t := by
  have := badBit (p:=p) (A:=A) s t
  unfold remat;split
  · next w => obtain ⟨X,x,_,a⟩ := w;have := x.bound s t;omega
  omega
omit h in
theorem fits {X : Matrix V} (x : Probes.Code p A X) (a : X i j=0) (s t : V) :
    X s t≤F s t := by
  rcases x.net.bit s t with b|b
  · have := rbit (p:=p) (A:=A) i j s t;omega
  have u : F s t=1 := if_pos ⟨X,x,a,b⟩
  omega
omit h in
theorem rsym : Sym F := by
  intro s t;unfold remat
  have e : (∃ X, Probes.Code p A X ∧ X i j=0 ∧ X s t=1) ↔
      (∃ X, Probes.Code p A X ∧ X i j=0 ∧ X t s=1) := by
    constructor <;> rintro ⟨X,x,a,b⟩ <;> exact ⟨X,x,a,by rw [x.net.sy];exact b⟩
  simp only [e]
omit h in
theorem rfloor (s : V) : deg p F s=0 ∨ 2≤deg p F s := by
  have a : 0≤S L (F s) := nn L _ (fun t _ => by have := rbit (p:=p) (A:=A) i j s t;omega)
  by_cases u : 0<S L (F s)
  · right
    obtain ⟨t,b⟩ := pick p.lines (F s) (rbit i j s) u
    have zz : ∃ X, Probes.Code p A X ∧ X i j=0 ∧ X s t=1 := by unfold remat at b;split at b <;> simp_all only [Int.zero_ne_one]
    obtain ⟨X,x,v,e⟩ := zz
    have w := term L (X s) (fun k _ => by have := x.net.bit s k;omega) t (p.lines.all t)
    obtain ⟨k,q⟩ := x.net.even s
    have z := mono L _ _ (fun k _ => fits i j x v s k)
    unfold deg at *;omega
  left;unfold deg;omega
def residual : Frame p A where
  mat := F
  bit := rbit i j
  sy := rsym i j
  subA := by
    intro s t;have := rbound (p:=p) (A:=A) i j s t
    rcases badBit (p:=p) (A:=A) s t with w|w
    · have := h.bitA s t;omega
    have := badEdge s t w;omega
  floorD := rfloor i j
theorem shrink (v : deg p B i=2) (e : B i j=1) :
    size p F+4≤faults p A := by
  have f : F i j=0 := if_neg (by rintro ⟨X,_,a,b⟩;omega)
  have u := mono L _ _ (fun t _ => rbound (p:=p) (A:=A) i j i t)
  have z : deg p F i=0 := by
    rcases rfloor (p:=p) (A:=A) i j i with r|r
    · exact r
    change deg p F i≤deg p B i at u
    have w := extSum p.lines (F i) (B i) (rbound i j i) (by change deg p F i=deg p B i;omega)
    rw [w,e] at f;contradiction
  have vanish : ∀ t, F i t=0 := by
    intro t
    have w := term L (F i) (fun s _ => by have := rbit (p:=p) (A:=A) i j i s;omega) t (p.lines.all t)
    change F i t≤deg p F i at w
    have := rbit (p:=p) (A:=A) i j i t;omega
  have d₁ : B i i=0 := by simp [bad,h.zero]
  have r : ∀ s t, F s t+eqI i s*B i t+eqI i t*B i s≤B s t := by
    intro s t
    by_cases a : i=s
    · subst s;simp [eqI,d₁,vanish]
    by_cases b : i=t
    · subst t;rw [rsym (p:=p) (A:=A) i j s i,badSym h s i];simp [eqI,d₁,vanish]
    simpa [eqI,a,b] using rbound (p:=p) (A:=A) i j s t
  have q := mono L _ _ (fun s _ => mono L _ _ (fun t _ => r s t))
  simp only [add,scale,right,deltaOne,Int.one_mul] at q
  change S L (B i)=2 at v
  change S L (fun s => S L (F s))+4≤S L (fun s => S L (B s))
  omega
theorem project {X : Matrix V} (x : Probes.Code p A X) (e : X i j=0) :
    Code p (residual h i j) X := ⟨x.net,x.mult,fits i j x e⟩
def Test (p : Boundary V W) (A : Matrix V) (i j a b c e : V) :=
  ∀ T, Probes.Label p A T → T i j=0 → T a b=0 → T c e=0 → ∀ s t, T s t=0
theorem prescribed (n : p.lines.ls.length=2850) (m : faults p A≤26)
    (v : deg p B i=2) (e : B i j=1) :
    ∃ a b c f, B a b=1 ∧ B c f=1 ∧ Test p A i j a b c f := by
  have cap : size p (residual h i j).mat≤22 := by
    change size p F≤22;have := shrink h i j v e;omega
  by_cases r : ∃ T, Probes.Label p A T ∧ T i j=0 ∧ Probes.Live T
  case neg =>
    refine ⟨i,j,i,j,e,e,?_⟩
    intro T t u _ _ s k;apply Classical.byContradiction;intro w
    exact r ⟨T,t,u,s,k,w⟩
  obtain ⟨T,t,u,l⟩ := r
  obtain ⟨X,x,⟨a,b,w⟩,o⟩ := t.normalize h l
  have aw : B a b=1 := by have := x.bound a b;have := badBit (p:=p) (A:=A) a b;omega
  by_cases r : ∃ Q, Probes.Label p A Q ∧ Q i j=0 ∧ Q a b=0 ∧ Probes.Live Q
  case neg =>
    refine ⟨a,b,a,b,aw,aw,?_⟩
    intro Q q u₁ u₂ _ s k;apply Classical.byContradiction;intro ww
    exact r ⟨Q,q,u₁,u₂,s,k,ww⟩
  obtain ⟨Q,q,u₁,u₂,l₁⟩ := r
  obtain ⟨Y,y,⟨c,f,w₁⟩,o₁⟩ := q.normalize h l₁
  have cw : B c f=1 := by have := y.bound c f;have := badBit (p:=p) (A:=A) c f;omega
  refine ⟨a,b,c,f,aw,cw,?_⟩
  intro R rr e₁ e₂ e₃ s k;apply Classical.byContradiction;intro ww
  obtain ⟨Z,z,⟨s₁,s₂,w₂⟩,o₂⟩ := rr.normalize h ⟨s,k,ww⟩
  exact triangular h (project h i j x (o i j u)) (project h i j y (o₁ i j u₁))
    (project h i j z (o₂ i j e₁)) n cap a b c f s₁ s₂ w (o₁ a b u₂) (o₂ a b e₂)
    w₁ (o₂ c f e₃) w₂
theorem three (n : p.lines.ls.length=2850) (m : faults p A≤26) (r : 0<faults p A) :
    ∃ u v a b c f, B u v=1 ∧ B a b=1 ∧ B c f=1 ∧
      ∀ T Q, Probes.Label p A T → Probes.Label p A Q →
      T u v=Q u v → T a b=Q a b → T c f=Q c f → T=Q := by
  obtain ⟨u,e⟩ := low h (original h n) r m
  change S L (B u)=2 at e
  obtain ⟨v,l⟩ := pick p.lines (B u) (badBit u) (by omega)
  obtain ⟨a,b,c,f,o,w,t⟩ := prescribed h u v n m e l
  refine ⟨u,v,a,b,c,f,l,o,w,?_⟩
  intro T Q x y r₁ r₂ r₃
  funext s k
  have z := t _ (x.subtract y) (by simp [r₁]) (by simp [r₂]) (by simp [r₃]) s k
  change T s k-Q s k=0 at z;omega
#print axioms shrink
#print axioms prescribed
#print axioms three
end Sparse
end Circuit
end Grid
end
end Residue
namespace Residue.Grid.Circuit.Sparse
open Boundary Flux Nine
open Probes (Live)
namespace Sharp
abbrev Old := Fin 5
abbrev New := Fin 6
abbrev Node := Sum Old New
def nodes : List Node := (List.finRange 5).map Sum.inl ++ (List.finRange 6).map Sum.inr
abbrev Slot := Fin 9
def cell : Old → New → Int × Slot
  | 4, 0 => (1,0)
  | 4, 1 => (-1,0)
  | 0, 0 => (1,1)
  | 1, 0 => (1,2)
  | 2, 1 => (1,3)
  | 2, 2 => (1,4)
  | 0, 2 => (-1,4)
  | 2, 4 => (1,5)
  | 1, 4 => (-1,5)
  | 3, 1 => (1,6)
  | 3, 3 => (1,7)
  | 0, 3 => (-1,7)
  | 3, 5 => (1,8)
  | 1, 5 => (-1,8)
  | _, _ => (0,0)
def signAt (i : Old) (j : New) := (cell i j).1
def inc (i : Old) (e : New) : Int := if signAt i e=0 then 0 else 1
def graph : Matrix Node
  | .inl i, .inr e => inc i e
  | .inr e, .inl i => inc i e
  | _, _ => 0
def lift (v : Slot → Int) : Matrix Node
  | .inl i, .inr e => signAt i e*v (cell i e).2
  | .inr e, .inl i => signAt i e*v (cell i e).2
  | _, _ => 0
def ix : Node → Node → Slot
  | .inl i, .inr e => (cell i e).2
  | .inr e, .inl i => (cell i e).2
  | _, _ => 0
def labels : Fin 15 → Slot → Int
  | 0, 4 => 1
  | 0, 5 => -1
  | 0, 7 => -1
  | 0, 8 => 1
  | 1, 3 => 1
  | 1, 5 => -1
  | 1, 6 => -1
  | 1, 8 => 1
  | 2, 3 => 1
  | 2, 4 => -1
  | 2, 6 => -1
  | 2, 7 => 1
  | 3, 1 => 1
  | 3, 2 => -1
  | 3, 7 => 1
  | 3, 8 => -1
  | 4, 1 => 1
  | 4, 2 => -1
  | 4, 4 => 1
  | 4, 5 => -1
  | 5, 0 => 1
  | 5, 2 => -1
  | 5, 6 => 1
  | 5, 8 => -1
  | 6, 0 => 1
  | 6, 2 => -1
  | 6, 3 => 1
  | 6, 5 => -1
  | 7, 0 => 1
  | 7, 1 => -1
  | 7, 6 => 1
  | 7, 7 => -1
  | 8, 0 => 1
  | 8, 1 => -1
  | 8, 3 => 1
  | 8, 4 => -1
  | 9, 1 => 1
  | 9, 2 => -1
  | 9, 3 => 1
  | 9, 5 => -1
  | 9, 6 => -1
  | 9, 7 => 1
  | 10, 1 => 1
  | 10, 2 => -1
  | 10, 3 => -1
  | 10, 4 => 1
  | 10, 6 => 1
  | 10, 8 => -1
  | 11, 0 => 1
  | 11, 2 => -1
  | 11, 4 => 1
  | 11, 5 => -1
  | 11, 6 => 1
  | 11, 7 => -1
  | 12, 0 => 1
  | 12, 2 => -1
  | 12, 3 => 1
  | 12, 4 => -1
  | 12, 7 => 1
  | 12, 8 => -1
  | 13, 0 => 1
  | 13, 1 => -1
  | 13, 4 => -1
  | 13, 5 => 1
  | 13, 6 => 1
  | 13, 8 => -1
  | 14, 0 => 1
  | 14, 1 => -1
  | 14, 3 => 1
  | 14, 5 => -1
  | 14, 7 => -1
  | 14, 8 => 1
  | _, _ => 0
set_option maxRecDepth 10000
set_option maxHeartbeats 85000000
theorem basic : nodes.Nodup ∧ nodes.length=11 ∧
    S nodes (fun i => S nodes (graph i))=28 := by decide
theorem allNodes (i : Node) : i∈nodes := by
  cases i <;> simp [nodes] <;> exact List.mem_ofFn.mpr ⟨_,rfl⟩
theorem simple (i j : Node) : graph i j=graph j i ∧ graph i i=0 ∧
    (graph i j=0 ∨ graph i j=1) := by
  cases i <;> cases j <;> simp [graph,inc] <;> exact Classical.em _
def short (i j : Node) := S nodes (fun k => graph i k*graph j k)+graph i j
theorem girth (i j : Node) (r : i≠j) : short i j≤1 := by
  cases i with
  | inl a =>
    cases j with
    | inl b => exact (by decide : ∀ i j : Old, i≠j → short (.inl i) (.inl j)≤1) a b (by intro e;apply r;rw [e])
    | inr b => exact (by decide : ∀ i : Old, ∀ j : New, short (.inl i) (.inr j)≤1) a b
  | inr a =>
    cases j with
    | inl b => exact (by decide : ∀ i : New, ∀ j : Old, short (.inr i) (.inl j)≤1) a b
    | inr b => exact (by decide : ∀ i j : New, i≠j → short (.inr i) (.inr j)≤1) a b (by intro e;apply r;rw [e])
theorem rows (t : Fin 15) (i : Node) : S nodes (lift (labels t) i)=0 := by
  cases i with
  | inl a => exact (by decide : ∀ u : Fin 15, ∀ i : Old, S nodes (lift (labels u) (.inl i))=0) t a
  | inr b => exact (by decide : ∀ u : Fin 15, ∀ i : New, S nodes (lift (labels u) (.inr i))=0) t b
theorem avoid (e f g : Slot) : ∃ t : Fin 15, labels t e=0 ∧ labels t f=0 ∧ labels t g=0 := by
  apply Classical.byContradiction;intro v
  exact (by decide : ∀ i j k : Slot, ¬∀ t : Fin 15, ¬(labels t i=0 ∧ labels t j=0 ∧ labels t k=0))
    e f g (fun t r => v ⟨t,r⟩)
theorem live (t : Fin 15) : Live (lift (labels t)) := by
  apply Classical.byContradiction;intro v
  exact (by decide : ∀ u : Fin 15, ¬∀ i : Old, ∀ j : New,
    lift (labels u) (.inl i) (.inr j)=0) t
    (fun i j => Classical.byContradiction (fun r => v ⟨.inl i,.inr j,r⟩))
theorem zeroAt (v : Slot → Int) (i j : Node) (a : v (ix i j)=0) : lift v i j=0 := by
  cases i <;> cases j <;> simp [ix,lift] at * <;> simp [a]
theorem obstruction (i j k r x y : Node) :
    ∃ T : Matrix Node, Sym T ∧ (∀ a b, T a b≠0 → graph a b=1) ∧
      (∀ a, S nodes (T a)=0) ∧ Live T ∧ T i j=0 ∧ T k r=0 ∧ T x y=0 := by
  obtain ⟨t,u,v,w⟩ := avoid (ix i j) (ix k r) (ix x y)
  refine ⟨lift (labels t),?_,?_,rows t,live t,zeroAt _ _ _ u,zeroAt _ _ _ v,zeroAt _ _ _ w⟩
  · intro a b;cases a <;> cases b <;> rfl
  intro a b;cases a <;> cases b <;> simp [lift,graph,inc] <;>
    intro e f <;> exact e
#print axioms basic
#print axioms allNodes
#print axioms simple
#print axioms girth
#print axioms obstruction
end Sharp
end Residue.Grid.Circuit.Sparse
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Residue
noncomputable section
namespace Grid
open Boundary
open scoped Classical
variable {V W : Type} {p : Boundary V W} {A : Matrix V} (h : p.Full A)
include h
local notation "K" => meet p
local notation "L" => p.lines.ls

namespace Circuit
open Flux Nine
namespace Star
local notation "P" => p.points.ls
local notation "B" => bad p A
def lineSum (p : Boundary V W) (i j k : V) :=
  S p.points.ls (fun w => defect p i j w * p.C k w)
theorem expand (i j k : V) : lineSum p i j k =
    S L (fun v => K i v*K j v*K k v)-8-7*K i k-7*K j k := by
  have t : S P (fun w => hits p i j w*p.C k w)=S L (fun v => K i v*K j v*K k v) := by
    unfold hits grid
    simp only [← right,Int.mul_assoc]
    rw [swap]
    congr 1;funext v
    rw [scale,scale,meetSym k v];rfl
  unfold lineSum defect
  simp only [Int.sub_mul,Int.one_mul,Int.mul_assoc,sub,scale,t,weight8 h];rfl
theorem exchange (i j k : V) (a : A i j=1) (b : A i k=1) :
    lineSum p i j k=lineSum p i k j := by
  rw [expand h,expand h,skewEdge h i j a,skewEdge h i k b,meetSym j k]
  simp only [Int.mul_right_comm (K i _) (K j _) (K k _)]
def block (p : Boundary V W) (A : Matrix V) (i j k : V) :=
  A i j*A i k*lineSum p i j k
variable (i : V)
local notation "M" => block p A i
theorem symmetric : Sym M := by
  intro j k;unfold block
  rcases h.bitA i j with a|a <;> rcases h.bitA i k with b|b <;>
    first | simp [a,b] <;> exact exchange h i j k a b
theorem diagonal (n : p.lines.ls.length=2850) (j : V) : M j j=0 := by
  unfold block
  rcases h.bitA i j with a|a
  · simp [a]
  have t : ∀ w, defect p i j w*p.C j w=0 := by
    intro w;rcases p.binary j w with b|b
    · simp [b]
    rw [defectSwap,endpoint h n j i (skewEdge h j i (by rw [h.sym,a])) w b,Int.zero_mul]
  simp only [lineSum,t,constant,Int.mul_zero]
theorem equilibrium (n : p.lines.ls.length=2850) (j : V) : S L (M j)=0 := by
  rw [show M j=(fun k => M k j) from funext (symmetric h i j)]
  have t : ∀ k, M k j=A i j*S P (fun w => flow p A w i k*p.C j w) := by
    intro k;unfold block lineSum flow
    simp only [Int.mul_assoc,scale];ac_rfl
  simp only [t,scale];rw [swap]
  simp only [right,balanced h _ n,Int.zero_mul,constant,Int.mul_zero]
theorem support (j k : V) (a : M j k≠0) : B i j=1 := by
  apply Classical.byContradiction;intro r
  have t : ∀ w, flow p A w i j=0 := fun w => Classical.byContradiction
    (fun e => r (link h w i j e).2)
  apply a
  unfold block lineSum;rw [Int.mul_comm (A i j),Int.mul_assoc,← scale]
  have z : ∀ w, A i j*(defect p i j w*p.C k w)=0 := by
    intro w;rw [← Int.mul_assoc];change flow p A w i j*_=0;rw [t,Int.zero_mul]
  simp only [z,constant,Int.mul_zero]
omit h in
theorem disjoint (T : Matrix V) (s : Sym T) (d : ∀ j, T j j=0)
    (z : ∀ j, S L (T j)=0) (j k : V) (a : T j k≠0) :
    ∃ x y, j≠x ∧ k≠x ∧ j≠y ∧ k≠y ∧ T x y≠0 := by
  apply Classical.byContradiction;intro r
  have e : j≠k := by intro b;subst k;exact a (d _)
  have t : ∀ x, T j x+T k x=eqI j x*T j k+eqI k x*T j k := by
    intro x
    by_cases u : j=x
    · subst x;simp [eqI,d,e,Ne.symm e,s k j]
    by_cases v : k=x
    · subst x;simp [eqI,d,e]
    have f : ∀ y, T x y=eqI j y*T j x+eqI k y*T k x := by
      intro y
      by_cases m : j=y
      · subst y;simp [eqI,Ne.symm e,s x j]
      by_cases l : k=y
      · subst y;simp [eqI,e,s x k]
      have b : T x y=0 := Classical.byContradiction (fun w => r ⟨x,y,u,v,m,l,w⟩)
      simp [eqI,m,l,b]
    have g := z x
    rw [funext f,add,right,right,deltaOne,deltaOne] at g
    simp [eqI,u,v];omega
  have q := congrArg (S L) (funext t)
  rw [add,z,z,add,right,right,deltaOne,deltaOne] at q
  omega
theorem fourRequired (n : p.lines.ls.length=2850) (j k : V) (a : M j k≠0) :
    4≤deg p B i := by
  obtain ⟨x,y,u,v,r,l,b⟩ := disjoint (p:=p) M (symmetric h i) (diagonal h i n)
    (equilibrium h i n) j k a
  have e : j≠k := by intro t;subst k;exact a (diagonal h i n _)
  have f : x≠y := by intro t;subst y;exact b (diagonal h i n _)
  have j₀ := support h i j k a
  have k₀ := support h i k j (by rw [symmetric h i k j];exact a)
  have x₀ := support h i x y b
  have y₀ := support h i y x (by rw [symmetric h i y x];exact b)
  have t : ∀ q, eqI j q+eqI k q+eqI x q+eqI y q≤B i q := by
    intro q
    have := badNonneg (p:=p) (A:=A) i q
    unfold eqI
    by_cases a₁ : j=q
    · subst q;simp [j₀,Ne.symm e,Ne.symm u,Ne.symm r]
    by_cases a₂ : k=q
    · subst q;simp [k₀,e,Ne.symm v,Ne.symm l]
    by_cases a₃ : x=q
    · subst q;simp [x₀,u,v,Ne.symm f]
    by_cases a₄ : y=q
    · subst q;simp [y₀,r,l,f]
    simp [a₁,a₂,a₃,a₄,this]
  have w := mono L _ _ (fun q _ => t q)
  rw [add,add,add,deltaOne,deltaOne,deltaOne,deltaOne] at w
  exact w
theorem localBalance (n : p.lines.ls.length=2850) (c : deg p B i≤3)
    (j k : V) (a : A i j=1) (b : A i k=1) : lineSum p i j k=0 := by
  have z : M j k=0 := Classical.byContradiction (fun t => by have := fourRequired h i n j k t;omega)
  simpa [block,a,b] using z
theorem starCount (n : p.lines.ls.length=2850) (c : deg p B i≤3)
    (j k : V) (a : A i j=1) (b : A i k=1) :
    S L (fun v => K i v*K j v*K k v)=8+7*K j k := by
  have t := localBalance h i n c j k a b
  rw [expand h,skewEdge h i k b] at t;omega
#print axioms exchange
#print axioms fourRequired
#print axioms localBalance
#print axioms starCount
end Star
end Circuit
end Grid
end
end Residue
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Residue
noncomputable section
namespace Grid
open Boundary
open scoped Classical
variable {V W : Type} {p : Boundary V W} {A : Matrix V} (h : p.Full A)
include h
local notation "K" => meet p
local notation "L" => p.lines.ls

namespace Circuit
open Flux Nine
namespace Star
local notation "P" => p.points.ls
local notation "B" => bad p A
local notation "U" => used p B
local notation "N" => S L U
local notation "D" => applyA p A U
omit h in
theorem bitU (i : V) : U i=0 ∨ U i=1 := by unfold used;split <;> simp
theorem dFloor (g : Cycle p B) (i : V) : 2*U i≤D i := by
  rw [← g.degrees]
  apply mono;intro j _
  rcases badBit (p:=p) (A:=A) i j with a|a
  · have := h.bitA i j;rcases bitU (p:=p) (A:=A) j with b|b <;> rw [b,a] <;> omega
  have q := term L (B j) (fun k _ => badNonneg j k) i (p.lines.all i)
  rw [g.symmetric j i,a] at q
  rw [badEdge i j a,a,show U j=1 from if_pos q];decide
theorem budget (g : Cycle p B) :
    S L (fun i => D i*D i-D i-2*U i)≤N*N-5*N := by
  have f : ∀ i, U i*applyA p A D i≤U i*(46+N) := by
    intro i;rcases bitU (p:=p) (A:=A) i with a|a
    · simp [a]
    rw [a,Int.one_mul,Int.one_mul]
    have e := application h U i
    have s := term L (fun j => K i j*U j)
      (fun j _ => Int.mul_nonneg (meetPos i j) (by have := bitU (p:=p) (A:=A) j;omega)) i (p.lines.all i)
    dsimp only at s;rw [onDiag h,a] at s
    have t := dFloor h g i
    rw [a] at t e;omega
  have q := mono L _ _ (fun i _ => f i)
  rw [← adjoint h.sym,right] at q
  have t : S L D=49*N := by
    unfold applyA;rw [swap]
    have r : ∀ j, S L (fun i => A i j*U j)=49*U j := by
      intro j;rw [right,show (fun i => A i j)=A j from funext (fun i => h.sym i j),h.regular]
    rw [funext r,scale]
  rw [Int.mul_add,Int.mul_comm _ 46] at q
  rw [sub,sub,t,scale];omega
def countOn (p : Boundary V W) (f : W → Int) (i : V) :=
  S p.points.ls (fun w => f w*p.C i w)
theorem pointUnique (w q : W) (d : w≠q) : S L (fun i => p.C i w*p.C i q)≤1 := by
  apply Classical.byContradiction;intro r
  obtain ⟨i,j,e,a,b⟩ := two p.lines (fun i => p.C i w*p.C i q) (by
    intro i;rcases p.binary i w with u|u <;> rcases p.binary i q with v|v <;> simp [u,v]) (by omega)
  have t : ∀ i, p.C i w*p.C i q=1 → p.C i w=1 ∧ p.C i q=1 := by
    intro i;rcases p.binary i w with u|u <;> rcases p.binary i q with v|v <;> simp [u,v]
  have z := atLeastTwo p.points (fun q => p.C i q*p.C j q)
    (fun x => Int.mul_nonneg (by have := p.binary i x;omega) (by have := p.binary j x;omega))
    w q d (by dsimp only;rw [(t i a).1,(t j b).1];decide) (by dsimp only;rw [(t i a).2,(t j b).2];decide)
  change 2≤K i j at z;have := small h i j e;omega
theorem pairCap (f g : W → Int) (a : Binary f) (b : Binary g) (d : ∀ w, f w*g w=0) :
    S L (fun i => countOn p f i*countOn p g i)≤S P f*S P g := by
  have t : ∀ i, countOn p f i*countOn p g i=
      S P (fun w => S P (fun q => f w*g q*(p.C i w*p.C i q))) := by
    intro i;unfold countOn;rw [← right];congr 1;funext w;rw [← scale];congr 1;funext q;ac_rfl
  rw [funext t,swap,← right];apply mono;intro w _
  rw [swap,← scale];apply mono;intro q _
  rw [scale]
  by_cases e : w=q
  · subst q;rw [d,Int.zero_mul];decide
  have := pointUnique h w q e
  rcases a w with u|u <;> rcases b q with v|v <;> rw [u,v] <;> omega
theorem mixed (f : W → Int) (away : ∀ w, f w=1 → loadAt p B w=0) (a : Binary f) :
    S L (fun i => D i*countOn p f i)=N*S P f := by
  have t : ∀ w, S L (fun i => D i*p.C i w)=N-loadAt p B w := by
    intro w;rw [adjoint h.sym]
    have r : ∀ i, U i*applyA p A (fun j => p.C j w) i=U i-U i*p.C i w := by
      intro i;unfold applyA;dsimp only;have := h.spread i w
      rcases bitU (p:=p) (A:=A) i with u|u <;> rw [u] <;> omega
    rw [funext r,sub];rfl
  unfold countOn
  simp only [← scale,Int.mul_left_comm (D _) (f _)]
  rw [swap];congr 1;funext w;rw [scale,t]
  rcases a w with u|u
  · simp [u]
  rw [away w u,u];omega
theorem matchCounts (n : p.lines.ls.length=2850) (v : faults p A≤16)
    (x y : V) (a : B x y=1) (k : V) (l : 0<D k) : lineSum p x y k=0 := by
  obtain ⟨i,e⟩ := pick p.lines (fun i => A k i*U i) (by
    intro i;rcases h.bitA k i with u|u <;> rcases bitU (p:=p) (A:=A) i with w|w <;> simp [u,w]) l
  have d : A i k=1 ∧ U i=1 := by
    rw [h.sym i k];rcases h.bitA k i with u|u <;> rcases bitU (p:=p) (A:=A) i with w|w <;>
      rw [u,w] at e ⊢ <;> first | contradiction | exact ⟨rfl,rfl⟩
  have m := (cycle h n v x y a).degrees i
  rw [d.2] at m
  obtain ⟨j,b⟩ := pick p.lines (B i) (badBit i) (by change 0<deg p B i;omega)
  obtain ⟨w,s⟩ := witness i j b
  have t := localBalance h i n (by omega) j k (badEdge i j b) d.1
  have r : ∀ q, defect p x y q*p.C k q=(defect p i j q*p.C k q)*
      (flow p A w i j*flow p A w x y) := by
    intro q
    have z := rankOne h n v w i j s q x y
    rw [show flow p A q x y=defect p x y q by simp [flow,badEdge x y a],
        show flow p A q i j=defect p i j q by simp [flow,badEdge i j b]] at z
    rw [z];ac_rfl
  unfold lineSum at t ⊢;rw [funext r,right,t,Int.zero_mul]
omit h in
theorem quadratic (a : Int) : 0≤a*(a-1) := by
  by_cases t : 1≤a
  · exact Int.mul_nonneg (by omega) (by omega)
  exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
omit h in
theorem price (d t u z : Int) (a : z=0 ∨ z=1) (b : 2*z≤d)
    (c : 0≤t) (e : 0≤u) (w : 0<d → t=u) (o : z=1 → t=0) :
    2*(d*t)≤d*d-d-2*z+2*(t*u) ∧ 8*(d*t)≤d*d-d-2*z+20*(t*u) := by
  by_cases y : d=0
  · rw [y];have := Int.mul_nonneg c e;omega
  rw [← w (by omega)]
  rcases a with r|r
  · have s := quadratic (d-t)
    have q := quadratic (d-4*t)
    have m := quadratic t
    simp only [Int.sub_mul,Int.mul_sub,Int.mul_one,Int.mul_assoc,Int.mul_left_comm t 4,
      Int.mul_left_comm d 4,Int.mul_comm t d] at s q m
    omega
  rw [o r,Int.mul_zero,Int.mul_zero]
  have := Int.mul_le_mul_of_nonneg_right (show 2≤d by omega) (show 0≤d by omega)
  omega
omit h in
theorem arithmetic (m r : Int) (a : m=6 ∨ m=8) (b : 1≤r)
    (s : 2*(m*r)≤m*m-5*m+2*(r*r)) (t : 8*(m*r)≤m*m-5*m+20*(r*r)) : 6≤r := by
  apply Classical.byContradiction;intro w
  have y : r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
  rcases a with h|h <;> rcases y with u|u|u|u|u <;> rw [h,u] at s t <;> omega
theorem twelve (n : p.lines.ls.length=2850) (v : faults p A≤16)
    (x y : V) (a : B x y=1) : 12≤spreadCost p x y := by
  let f : W → Int := fun w => if defect p x y w=1 then 1 else 0
  let g : W → Int := fun w => if defect p x y w= -1 then 1 else 0
  have bf : Binary f := by intro w;unfold f;split <;> simp
  have bg : Binary g := by intro w;unfold g;split <;> simp
  have t : ∀ w, defect p x y w= -1 ∨ defect p x y w=0 ∨ defect p x y w=1 := by
    intro w;have s := (signed h n v w).tri x y;unfold flow at s;rw [badEdge x y a,Int.one_mul] at s;exact s
  have e : ∀ w, defect p x y w=f w-g w := by
    intro w;unfold f g;rcases t w with r|r|r <;> rw [r] <;> decide
  have q : ∀ w, defect p x y w*defect p x y w=f w+g w := by
    intro w;unfold f g;rcases t w with r|r|r <;> rw [r] <;> decide
  have d : ∀ w, f w*g w=0 := by
    intro w;unfold f g;rcases t w with r|r|r <;> rw [r] <;> decide
  have zero := defectZero h n x y (skewEdge h x y (badEdge x y a))
  rw [funext e,sub] at zero
  have cost : spreadCost p x y=S P f+S P g := by unfold spreadCost;rw [funext q,add]
  have away : ∀ w, f w=1 → loadAt p B w=0 := by
    intro w u;apply avoided h n v x y a w;intro r;simp [f,r] at u
  have c := cycle h n v x y a
  have p₀ := pairCap h f g bf bg d
  rw [show S P g=S P f by omega] at p₀
  have m := mixed h f away bf
  have l := budget h c
  have t₀ : ∀ i, U i=1 → countOn p f i=0 := by
    intro i u;have z : ∀ w, f w*p.C i w=0 := by
      intro w;rcases bf w with r|r
      · rw [r,Int.zero_mul]
      have s := term L (fun j => U j*p.C j w)
        (fun j _ => Int.mul_nonneg (by have := bitU (p:=p) (A:=A) j;omega)
          (by have := p.binary j w;omega)) i (p.lines.all i)
      change U i*p.C i w≤loadAt p B w at s
      rw [u,away w r] at s;rw [r];have := p.binary i w;omega
    unfold countOn;rw [funext z,constant,Int.mul_zero]
  have t₁ : ∀ i, 0<D i → countOn p f i=countOn p g i := by
    intro i u;have z := matchCounts h n v x y a i u
    unfold lineSum at z;simp only [e,Int.sub_mul,sub] at z
    unfold countOn;omega
  have t₂ : ∀ F : W → Int, Binary F → ∀ i, 0≤countOn p F i := by
    intro F r i;apply nn;intro w _
    exact Int.mul_nonneg (by have := r w;omega) (by have := p.binary i w;omega)
  have prices := fun i => price (D i) (countOn p f i) (countOn p g i) (U i)
    (bitU i) (dFloor h c i) (t₂ f bf i) (t₂ g bg i) (t₁ i) (t₀ i)
  have s := mono L _ _ (fun i _ => (prices i).1)
  have o := mono L _ _ (fun i _ => (prices i).2)
  rw [scale,m,add,scale] at s o
  obtain ⟨r,r₀,r₁,_⟩ := costRange h n v x y a
  have := arithmetic N (S P f) c.order (by omega) (by omega) (by omega)
  omega
#print axioms budget
#print axioms matchCounts
#print axioms twelve
end Star
end Circuit
end Grid
end
end Residue
namespace Fourteen
set_option autoImplicit false
set_option maxHeartbeats 8000000
abbrev Edge := Fin 14
abbrev Label := Edge → Int
namespace P
-- Edge list [(0, 8), (0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6), (3, 5), (3, 9), (4, 6), (4, 7), (5, 7), (6, 9), (7, 8)]
structure Balanced (f : Label) : Prop where
  v0 : f 0+f 1+f 2=0
  v1 : f 1+f 3+f 4=0
  v2 : f 2+f 5+f 6=0
  v3 : f 3+f 7+f 8=0
  v4 : f 4+f 9+f 10=0
  v5 : f 5+f 7+f 11=0
  v6 : f 6+f 9+f 12=0
  v7 : f 10+f 11+f 13=0
  v8 : f 0+f 13=0
  v9 : f 8+f 12=0
def Seen (f g : Label) := f 1=g 1 ∧ f 6=g 6 ∧ f 7=g 7
def dir (e : Edge) : Int := match e.val with
  | 0 => 1
  | 1 => 0
  | 2 => -1
  | 3 => 1
  | 4 => -1
  | 5 => 1
  | 6 => 0
  | 7 => 0
  | 8 => -1
  | 9 => -1
  | 10 => 2
  | 11 => -1
  | 12 => 1
  | 13 => -1
  | _ => 0
theorem kernel {f g : Label} (a : Balanced f) (b : Balanced g) (s : Seen f g) :
    ∀ e, f e-g e=dir e*(f 0-g 0) := by
  cases a;cases b;obtain ⟨_,_,_⟩ := s
  intro e
  have h : e=0 ∨ e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 ∨ e=6 ∨ e=7 ∨ e=8 ∨ e=9 ∨ e=10 ∨ e=11 ∨ e=12 ∨ e=13 := (by decide : ∀ q : Edge, q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13) e
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show dir 0=(1:Int) by decide];omega
  · rw [show dir 1=(0:Int) by decide];omega
  · rw [show dir 2=(-1:Int) by decide];omega
  · rw [show dir 3=(1:Int) by decide];omega
  · rw [show dir 4=(-1:Int) by decide];omega
  · rw [show dir 5=(1:Int) by decide];omega
  · rw [show dir 6=(0:Int) by decide];omega
  · rw [show dir 7=(0:Int) by decide];omega
  · rw [show dir 8=(-1:Int) by decide];omega
  · rw [show dir 9=(-1:Int) by decide];omega
  · rw [show dir 10=(2:Int) by decide];omega
  · rw [show dir 11=(-1:Int) by decide];omega
  · rw [show dir 12=(1:Int) by decide];omega
  · rw [show dir 13=(-1:Int) by decide];omega
theorem anchor {f g : Label} (a : Balanced f) (b : Balanced g) (s : Seen f g)
    (e : Edge) (r : dir e ≠ 0) (q : f e=g e) : f=g := by
  have z := kernel a b s e
  rw [q,Int.sub_self] at z
  have y := (Int.mul_eq_zero.mp z.symm).resolve_left r
  funext u
  have w := kernel a b s u
  rw [y,Int.mul_zero] at w;omega
theorem rangeBound {f : Label} (a : Balanced f) (l : ∀ i, -1≤f i) :
    -1≤f 10 ∧ f 10≤2 := by
  cases a
  have z0 := l 0
  have z1 := l 1
  have z2 := l 2
  have z3 := l 3
  have z4 := l 4
  have z5 := l 5
  have z6 := l 6
  have z7 := l 7
  have z8 := l 8
  have z9 := l 9
  have z10 := l 10
  have z11 := l 11
  have z12 := l 12
  have z13 := l 13
  omega
theorem recover {f g : Label} (a : Balanced f) (b : Balanced g) (s : Seen f g)
    (l : ∀ i, -1≤f i) (r : ∀ i, -1≤g i) (bit : 0<f 10 ↔ 0<g 10) : f=g := by
  have z := kernel a b s 10
  rw [show dir 10=2 by decide] at z
  have := rangeBound a l
  have := rangeBound b r
  exact anchor a b s 10 (by decide) (by omega)
theorem onAxis {f g : Label} (a : Balanced f) (b : Balanced g) (s : Seen f g)
    (r : (f 0=g 0 ∧ f 1=g 1 ∧ f 2=g 2) ∨ (f 1=g 1 ∧ f 3=g 3 ∧ f 4=g 4) ∨ (f 2=g 2 ∧ f 5=g 5 ∧ f 6=g 6) ∨ (f 3=g 3 ∧ f 7=g 7 ∧ f 8=g 8) ∨ (f 4=g 4 ∧ f 9=g 9 ∧ f 10=g 10) ∨ (f 5=g 5 ∧ f 7=g 7 ∧ f 11=g 11) ∨ (f 6=g 6 ∧ f 9=g 9 ∧ f 12=g 12) ∨ (f 10=g 10 ∧ f 11=g 11 ∧ f 13=g 13) ∨ (f 0=g 0 ∧ f 13=g 13) ∨ (f 8=g 8 ∧ f 12=g 12)) : f=g := by
  rcases r with h|h|h|h|h|h|h|h|h|h
  · exact anchor a b s 0 (by decide) (by obtain ⟨_,_,_⟩ := h;assumption)
  · exact anchor a b s 3 (by decide) (by obtain ⟨_,_,_⟩ := h;assumption)
  · exact anchor a b s 2 (by decide) (by obtain ⟨_,_,_⟩ := h;assumption)
  · exact anchor a b s 3 (by decide) (by obtain ⟨_,_,_⟩ := h;assumption)
  · exact anchor a b s 4 (by decide) (by obtain ⟨_,_,_⟩ := h;assumption)
  · exact anchor a b s 5 (by decide) (by obtain ⟨_,_,_⟩ := h;assumption)
  · exact anchor a b s 9 (by decide) (by obtain ⟨_,_,_⟩ := h;assumption)
  · exact anchor a b s 10 (by decide) (by obtain ⟨_,_,_⟩ := h;assumption)
  · exact anchor a b s 0 (by decide) (by obtain ⟨_,_⟩ := h;assumption)
  · exact anchor a b s 8 (by decide) (by obtain ⟨_,_⟩ := h;assumption)
#print axioms kernel
#print axioms recover
#print axioms onAxis
#print axioms rangeBound
end P
namespace K
-- Edge list [(0, 1), (0, 6), (0, 7), (1, 8), (1, 2), (2, 10), (2, 9), (3, 9), (3, 4), (3, 6), (4, 8), (4, 5), (5, 10), (5, 7)]
structure Balanced (f : Label) : Prop where
  v0 : f 0+f 1+f 2=0
  v1 : f 0+f 3+f 4=0
  v2 : f 4+f 5+f 6=0
  v3 : f 7+f 8+f 9=0
  v4 : f 8+f 10+f 11=0
  v5 : f 11+f 12+f 13=0
  v6 : f 1+f 9=0
  v7 : f 2+f 13=0
  v8 : f 3+f 10=0
  v9 : f 6+f 7=0
  v10 : f 5+f 12=0
def Seen (f g : Label) := f 0=g 0 ∧ f 5=g 5 ∧ f 8=g 8
def dir (e : Edge) : Int := match e.val with
  | 0 => 0
  | 1 => 1
  | 2 => -1
  | 3 => -1
  | 4 => 1
  | 5 => 0
  | 6 => -1
  | 7 => 1
  | 8 => 0
  | 9 => -1
  | 10 => 1
  | 11 => -1
  | 12 => 0
  | 13 => 1
  | _ => 0
theorem kernel {f g : Label} (a : Balanced f) (b : Balanced g) (s : Seen f g) :
    ∀ e, f e-g e=dir e*(f 1-g 1) := by
  cases a;cases b;obtain ⟨_,_,_⟩ := s
  intro e
  have h : e=0 ∨ e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 ∨ e=6 ∨ e=7 ∨ e=8 ∨ e=9 ∨ e=10 ∨ e=11 ∨ e=12 ∨ e=13 := (by decide : ∀ q : Edge, q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13) e
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show dir 0=(0:Int) by decide];omega
  · rw [show dir 1=(1:Int) by decide];omega
  · rw [show dir 2=(-1:Int) by decide];omega
  · rw [show dir 3=(-1:Int) by decide];omega
  · rw [show dir 4=(1:Int) by decide];omega
  · rw [show dir 5=(0:Int) by decide];omega
  · rw [show dir 6=(-1:Int) by decide];omega
  · rw [show dir 7=(1:Int) by decide];omega
  · rw [show dir 8=(0:Int) by decide];omega
  · rw [show dir 9=(-1:Int) by decide];omega
  · rw [show dir 10=(1:Int) by decide];omega
  · rw [show dir 11=(-1:Int) by decide];omega
  · rw [show dir 12=(0:Int) by decide];omega
  · rw [show dir 13=(1:Int) by decide];omega
theorem anchor {f g : Label} (a : Balanced f) (b : Balanced g) (s : Seen f g)
    (e : Edge) (r : dir e ≠ 0) (q : f e=g e) : f=g := by
  have z := kernel a b s e
  rw [q,Int.sub_self] at z
  have y := (Int.mul_eq_zero.mp z.symm).resolve_left r
  funext u
  have w := kernel a b s u
  rw [y,Int.mul_zero] at w;omega
theorem rangeBound {f : Label} (a : Balanced f) (l : ∀ i, -1≤f i) :
    -1≤f 1 ∧ f 1≤1 := by
  cases a
  have z0 := l 0
  have z1 := l 1
  have z2 := l 2
  have z3 := l 3
  have z4 := l 4
  have z5 := l 5
  have z6 := l 6
  have z7 := l 7
  have z8 := l 8
  have z9 := l 9
  have z10 := l 10
  have z11 := l 11
  have z12 := l 12
  have z13 := l 13
  omega
theorem recover {f g : Label} (a : Balanced f) (b : Balanced g) (s : Seen f g)
    (readout : f 1=g 1) : f=g := anchor a b s 1 (by decide) readout
theorem onAxis {f g : Label} (a : Balanced f) (b : Balanced g) (s : Seen f g)
    (r : (f 0=g 0 ∧ f 1=g 1 ∧ f 2=g 2) ∨ (f 0=g 0 ∧ f 3=g 3 ∧ f 4=g 4) ∨ (f 4=g 4 ∧ f 5=g 5 ∧ f 6=g 6) ∨ (f 7=g 7 ∧ f 8=g 8 ∧ f 9=g 9) ∨ (f 8=g 8 ∧ f 10=g 10 ∧ f 11=g 11) ∨ (f 11=g 11 ∧ f 12=g 12 ∧ f 13=g 13) ∨ (f 1=g 1 ∧ f 9=g 9) ∨ (f 2=g 2 ∧ f 13=g 13) ∨ (f 3=g 3 ∧ f 10=g 10) ∨ (f 6=g 6 ∧ f 7=g 7)) : f=g := by
  rcases r with h|h|h|h|h|h|h|h|h|h
  · exact anchor a b s 1 (by decide) (by obtain ⟨_,_,_⟩ := h;assumption)
  · exact anchor a b s 3 (by decide) (by obtain ⟨_,_,_⟩ := h;assumption)
  · exact anchor a b s 4 (by decide) (by obtain ⟨_,_,_⟩ := h;assumption)
  · exact anchor a b s 7 (by decide) (by obtain ⟨_,_,_⟩ := h;assumption)
  · exact anchor a b s 10 (by decide) (by obtain ⟨_,_,_⟩ := h;assumption)
  · exact anchor a b s 11 (by decide) (by obtain ⟨_,_,_⟩ := h;assumption)
  · exact anchor a b s 1 (by decide) (by obtain ⟨_,_⟩ := h;assumption)
  · exact anchor a b s 2 (by decide) (by obtain ⟨_,_⟩ := h;assumption)
  · exact anchor a b s 3 (by decide) (by obtain ⟨_,_⟩ := h;assumption)
  · exact anchor a b s 6 (by decide) (by obtain ⟨_,_⟩ := h;assumption)
#print axioms kernel
#print axioms recover
#print axioms onAxis
#print axioms rangeBound
end K
end Fourteen
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Residue
noncomputable section
namespace Grid
open Boundary
open scoped Classical
variable {V W : Type} {p : Boundary V W} {A : Matrix V} (h : p.Full A)
include h
local notation "K" => meet p
local notation "L" => p.lines.ls

namespace Circuit
open Flux Nine
namespace Star
local notation "P" => p.points.ls
local notation "B" => bad p A
def bridge (p : Boundary V W) (i : V) (x y : W) :=
  S p.lines.ls (fun v => meet p i v*p.C v x*p.C v y)
variable (i j k : V)
omit h in
theorem bridgeSym (x y : W) : bridge p i x y=bridge p i y x := by
  unfold bridge;congr 1;funext v;ac_rfl
theorem separated (a : A i j=1) (b : A i k=1) (d : j≠k) : K j k=0 := by
  have z := h.path j k
  change _+_+K j k=_ at z
  rw [show eqI j k=0 from if_neg d] at z
  have s := term L (fun v => A j v*A k v)
    (fun v _ => Int.mul_nonneg (by have := h.bitA j v;omega) (by have := h.bitA k v;omega)) i (p.lines.all i)
  dsimp only at s;rw [h.sym j i,h.sym k i,a,b] at s
  have := h.bitA j k;have := meetPos (p:=p) j k;omega
theorem outside (a : A i j=1) (b : A i k=1) (d : j≠k)
    (x : W) (u : p.C j x=1) : p.C i x=0 ∧ p.C k x=0 := by
  refine ⟨adjacentOff h j i (by rw [h.sym,a]) x u,?_⟩
  rcases p.binary k x with r|r
  · exact r
  have := incidence j x u k r;have := separated h i j k a b d;omega
theorem binaryBridge (a : A i j=1) (b : A i k=1) (d : j≠k)
    (x y : W) (u : p.C j x=1) (v : p.C k y=1) :
    bridge p i x y=0 ∨ bridge p i x y=1 := by
  obtain ⟨m,r⟩ := outside h i j k a b d x u
  have t : x≠y := by intro w;subst y;omega
  have z := pointUnique h x y t
  have q : ∀ l, 0≤K i l*p.C l x*p.C l y ∧ K i l*p.C l x*p.C l y≤p.C l x*p.C l y := by
    intro l
    by_cases e : i=l
    · subst l;simp [m]
    have := small h i l e;have := meetPos (p:=p) i l
    rcases p.binary l x with a₁|a₁ <;> rcases p.binary l y with a₂|a₂ <;> rw [a₁,a₂] <;> omega
  have := nn L _ (fun l _ => (q l).1)
  have := mono L _ _ (fun l _ => (q l).2)
  unfold bridge;omega
omit h in
theorem lineRead (x : W) : S P (fun y => bridge p i x y*p.C k y)=hits p i k x := by
  unfold bridge hits grid
  simp only [← right,Int.mul_assoc];rw [swap]
  congr 1;funext v
  rw [scale,scale,meetSym k v];unfold meet;ac_rfl
theorem degreeRead (a : A i j=1) (b : A i k=1) (d : j≠k)
    (x : W) (u : p.C j x=1) :
    S P (fun y => bridge p i x y*p.C k y)=1+defect p i k x := by
  obtain ⟨m,r⟩ := outside h i j k a b d x u
  rw [lineRead];unfold defect;rw [m,r];omega
theorem functionality (a : A i j=1) (b : A i k=1) (d : j≠k)
    (e : B i k=0) (x : W) (u : p.C j x=1) :
    ∃ y, p.C k y=1 ∧ bridge p i x y=1 ∧ ∀ z, p.C k z=1 → bridge p i x z=1 → y=z := by
  let f := fun y => bridge p i x y*p.C k y
  have q : Binary f := by
    intro y;unfold f;rcases p.binary k y with r|r
    · simp [r]
    rw [r,Int.mul_one];exact binaryBridge h i j k a b d x y u r
  have m : defect p i k x=0 := by
    apply Classical.byContradiction;intro z
    have w : B i k=1 := if_pos ⟨b,x,z⟩;omega
  have t : S P f=1 := by unfold f;rw [degreeRead h i j k a b d x u,m];decide
  obtain ⟨y,r⟩ := pick p.points f q (by omega)
  have w : p.C k y=1 := (p.binary k y).resolve_left (by intro z;simp [f,z] at r)
  refine ⟨y,w,by simpa [f,w] using r,?_⟩
  intro z l g;apply Classical.byContradiction;intro h₁
  have := atLeastTwo p.points f (fun y => by have := q y;omega) y z h₁ r (by simp [f,l,g])
  omega
#print axioms binaryBridge
#print axioms degreeRead
#print axioms functionality
end Star
end Circuit
end Grid
end
end Residue
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 8000
namespace Fourteen.Game
abbrev Reply := Int × Int × Int × Int
structure Pack where
  a : Label
  b : Label
  c : Label
  d : Label
def readAt (u : Pack) (e : Edge) : Reply := (u.a e,u.b e,u.c e,u.d e)
def neg (f : Label) : Label := fun e => -f e
inductive Orbit (u : Pack) : Pack → Prop where
  | base : Orbit u u
  | flipC : Orbit u ⟨u.a,u.b,neg u.c,u.d⟩
  | flipD : Orbit u ⟨u.a,u.b,u.c,neg u.d⟩
  | swap : Orbit u ⟨u.a,u.b,u.d,u.c⟩
  | both : Orbit u ⟨u.a,u.b,neg u.d,neg u.c⟩
def bitRange (f : Label) : Bool := decide (∀ j : Edge, -1≤f j ∧ f j≤1)
def good (valid : Label → Bool) (u : Pack) (i j k l : Edge) : Bool :=
 valid u.a && valid u.b && valid u.c && valid u.d &&
 (readAt u i == (1,0,0,0)) && (readAt u j == (0,1,0,0)) &&
 (readAt u k == (0,0,1,0)) && (readAt u l == (0,0,0,1)) &&
 decide (∀ e : Edge, readAt u e ≠ (0,0,0,0))
def Ready (valid : Label → Bool) (u : Pack) (i j : Edge) : Prop :=
 (∃ p q r s, good valid u p q r s = true) ∧
 readAt u i=(1,0,0,0) ∧ u.c j=0 ∧ u.d j=0
def Class (valid : Label → Bool) (v : Pack) :=
 ∃ u p q r s, good valid u p q r s = true ∧ Orbit u v
def DistinguishFails (valid : Label → Bool) :=
 ∀ (i : Edge) (second : Reply → Edge) (third : Reply → Reply → Edge),
 ∃ u v, Class valid u ∧ Class valid v ∧ u≠v ∧
   readAt u i=readAt v i ∧
   readAt u (second (readAt u i))=readAt v (second (readAt v i)) ∧
   readAt u (third (readAt u i) (readAt u (second (readAt u i))))=
   readAt v (third (readAt v i) (readAt v (second (readAt v i))))
theorem obstruct (valid : Label → Bool)
    (rng : ∀ f, valid f=true → ∀ e, -1≤f e ∧ f e≤1)
    (supply : ∀ i j, ∃ u, Ready valid u i j) : DistinguishFails valid := by
  intro i second third
  let j := second (1,0,0,0)
  obtain ⟨u,⟨p,q,r,s,h⟩,e,c,d⟩ := supply i j
  let k := third (1,0,0,0) (readAt u j)
  have x := h
  simp only [good,Bool.and_eq_true,beq_iff_eq] at x
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,hc⟩,hd⟩,_⟩,_⟩,hr⟩,hs⟩,_⟩ := x
  have a := rng _ hc k
  have b := rng _ hd k
  have er : u.c r=1 ∧ u.d r=0 := by simp [readAt] at hr;exact hr.2.2
  have es : u.d s=1 := by simp [readAt] at hs;exact hs.2.2.2
  have z : ∃ v, Orbit u v ∧ u≠v ∧ readAt u k=readAt v k := by
    by_cases l : u.c k=0
    · refine ⟨_,Orbit.flipC,?_,by simp [readAt,neg,l]⟩
      intro w;have := congrArg (fun t => Pack.c t r) w;dsimp [neg] at this;omega
    by_cases m : u.d k=0
    · refine ⟨_,Orbit.flipD,?_,by simp [readAt,neg,m]⟩
      intro w;have := congrArg (fun t => Pack.d t s) w;dsimp [neg] at this;omega
    by_cases v : u.c k=u.d k
    · refine ⟨_,Orbit.swap,?_,by simp [readAt,v]⟩
      intro w;have := congrArg (fun t => Pack.c t r) w;dsimp at this;omega
    refine ⟨_,Orbit.both,?_,by simp [readAt,neg];omega⟩
    intro w;have := congrArg (fun t => Pack.c t r) w;dsimp [neg] at this;omega
  obtain ⟨v,w,vn,z⟩ := z
  have eq : ∀ t, u.c t=0 → u.d t=0 → readAt u t=readAt v t := by
    intro t l m;cases w <;> simp [readAt,neg,l,m]
  have ci : u.c i=0 ∧ u.d i=0 := by simp [readAt] at e;exact e.2.2
  have h₁ := eq i ci.1 ci.2
  have h₂ := eq j c d
  refine ⟨u,v,⟨u,p,q,r,s,h,Orbit.base⟩,⟨u,p,q,r,s,h,w⟩,vn,h₁,?_,?_⟩
  · rw [← h₁,e];exact h₂
  rw [← h₁,e];change readAt u (third _ (readAt u j))=readAt v (third _ (readAt v j))
  rw [← h₂];exact z
#print axioms obstruct
end Fourteen.Game
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 8000
namespace Fourteen.Game
structure Card where
  u : Pack
  p : Edge
  q : Edge
  r : Edge
  s : Edge
def check (valid : Label → Bool) (i j : Edge) (b : Card) : Bool :=
 good valid b.u b.p b.q b.r b.s && (readAt b.u i == (1,0,0,0)) &&
 (b.u.c j == 0) && (b.u.d j == 0)
theorem obtainReady (valid : Label → Bool) (i j : Edge) (b : Card)
    (h : check valid i j b=true) : ∃ u, Ready valid u i j := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨b.u,⟨_,_,_,_,h.1.1.1⟩,h.1.1.2,h.1.2,h.2⟩
namespace TypeP
def valid (f : Label) : Bool := bitRange f && decide (
  f 0+f 1+f 2=0 ∧
  f 1+f 3+f 4=0 ∧
  f 2+f 5+f 6=0 ∧
  f 3+f 7+f 8=0 ∧
  f 4+f 9+f 10=0 ∧
  f 5+f 7+f 11=0 ∧
  f 6+f 9+f 12=0 ∧
  f 10+f 11+f 13=0 ∧
  f 0+f 13=0 ∧
  f 8+f 12=0)
theorem balanced (f : Label) (h : valid f=true) : Fourteen.P.Balanced f := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩ := h.2
  exact ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩
def t0 (e : Edge) : Int := match e.val with
  | 1 => 1
  | 2 => -1
  | 3 => -1
  | 6 => 1
  | 7 => 1
  | 9 => -1
  | 10 => 1
  | 11 => -1
  | _ => 0
def t1 (e : Edge) : Int := match e.val with
  | 7 => 1
  | 8 => -1
  | 9 => -1
  | 10 => 1
  | 11 => -1
  | 12 => 1
  | _ => 0
def t2 (e : Edge) : Int := match e.val with
  | 0 => 1
  | 2 => -1
  | 6 => 1
  | 9 => -1
  | 10 => 1
  | 13 => -1
  | _ => 0
def t3 (e : Edge) : Int := match e.val with
  | 3 => -1
  | 4 => 1
  | 5 => -1
  | 6 => 1
  | 7 => 1
  | 9 => -1
  | _ => 0
def t4 (e : Edge) : Int := match e.val with
  | 0 => 1
  | 1 => -1
  | 3 => 1
  | 8 => -1
  | 9 => -1
  | 10 => 1
  | 12 => 1
  | 13 => -1
  | _ => 0
def t5 (e : Edge) : Int := match e.val with
  | 1 => -1
  | 2 => 1
  | 4 => 1
  | 5 => -1
  | 7 => 1
  | 8 => -1
  | 9 => -1
  | 12 => 1
  | _ => 0
def t6 (e : Edge) : Int := match e.val with
  | 0 => 1
  | 1 => -1
  | 4 => 1
  | 5 => -1
  | 6 => 1
  | 9 => -1
  | 11 => 1
  | 13 => -1
  | _ => 0
def t7 (e : Edge) : Int := match e.val with
  | 1 => 1
  | 2 => -1
  | 4 => -1
  | 5 => 1
  | 10 => 1
  | 11 => -1
  | _ => 0
def t8 (e : Edge) : Int := match e.val with
  | 0 => -1
  | 1 => 1
  | 3 => -1
  | 7 => 1
  | 11 => -1
  | 13 => 1
  | _ => 0
def t9 (e : Edge) : Int := match e.val with
  | 3 => 1
  | 4 => -1
  | 5 => 1
  | 6 => -1
  | 8 => -1
  | 10 => 1
  | 11 => -1
  | 12 => 1
  | _ => 0
def t10 (e : Edge) : Int := match e.val with
  | 0 => -1
  | 2 => 1
  | 6 => -1
  | 7 => 1
  | 8 => -1
  | 11 => -1
  | 12 => 1
  | 13 => 1
  | _ => 0
def t11 (e : Edge) : Int := match e.val with
  | 1 => 1
  | 2 => -1
  | 3 => -1
  | 6 => 1
  | 8 => 1
  | 12 => -1
  | _ => 0
def t12 (e : Edge) : Int := match e.val with
  | 0 => 1
  | 2 => -1
  | 3 => 1
  | 4 => -1
  | 5 => 1
  | 7 => -1
  | 10 => 1
  | 13 => -1
  | _ => 0
def t13 (e : Edge) : Int := match e.val with
  | 0 => -1
  | 2 => 1
  | 3 => -1
  | 4 => 1
  | 5 => -1
  | 7 => 1
  | 10 => -1
  | 13 => 1
  | _ => 0
def t14 (e : Edge) : Int := match e.val with
  | 1 => -1
  | 2 => 1
  | 3 => 1
  | 6 => -1
  | 8 => -1
  | 12 => 1
  | _ => 0
def t15 (e : Edge) : Int := match e.val with
  | 0 => 1
  | 2 => -1
  | 6 => 1
  | 7 => -1
  | 8 => 1
  | 11 => 1
  | 12 => -1
  | 13 => -1
  | _ => 0
def t16 (e : Edge) : Int := match e.val with
  | 3 => -1
  | 4 => 1
  | 5 => -1
  | 6 => 1
  | 8 => 1
  | 10 => -1
  | 11 => 1
  | 12 => -1
  | _ => 0
def t17 (e : Edge) : Int := match e.val with
  | 0 => 1
  | 1 => -1
  | 3 => 1
  | 7 => -1
  | 11 => 1
  | 13 => -1
  | _ => 0
def t18 (e : Edge) : Int := match e.val with
  | 1 => -1
  | 2 => 1
  | 4 => 1
  | 5 => -1
  | 10 => -1
  | 11 => 1
  | _ => 0
def t19 (e : Edge) : Int := match e.val with
  | 0 => -1
  | 1 => 1
  | 4 => -1
  | 5 => 1
  | 6 => -1
  | 9 => 1
  | 11 => -1
  | 13 => 1
  | _ => 0
def t20 (e : Edge) : Int := match e.val with
  | 1 => 1
  | 2 => -1
  | 4 => -1
  | 5 => 1
  | 7 => -1
  | 8 => 1
  | 9 => 1
  | 12 => -1
  | _ => 0
def t21 (e : Edge) : Int := match e.val with
  | 0 => -1
  | 1 => 1
  | 3 => -1
  | 8 => 1
  | 9 => 1
  | 10 => -1
  | 12 => -1
  | 13 => 1
  | _ => 0
def t22 (e : Edge) : Int := match e.val with
  | 3 => 1
  | 4 => -1
  | 5 => 1
  | 6 => -1
  | 7 => -1
  | 9 => 1
  | _ => 0
def t23 (e : Edge) : Int := match e.val with
  | 0 => -1
  | 2 => 1
  | 6 => -1
  | 9 => 1
  | 10 => -1
  | 13 => 1
  | _ => 0
def t24 (e : Edge) : Int := match e.val with
  | 7 => -1
  | 8 => 1
  | 9 => 1
  | 10 => -1
  | 11 => 1
  | 12 => -1
  | _ => 0
def t25 (e : Edge) : Int := match e.val with
  | 1 => -1
  | 2 => 1
  | 3 => 1
  | 6 => -1
  | 7 => -1
  | 9 => 1
  | 10 => -1
  | 11 => 1
  | _ => 0
theorem bound (f : Label) (w : valid f=true) : ∀ e, -1≤f e ∧ f e≤1 := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp w).1
def deck0 (j : Edge) : Card := match j.val with
  | 0 => ⟨⟨t2,t7,t9,t1⟩,0,1,3,7⟩
  | 1 => ⟨⟨t2,t7,t9,t1⟩,0,1,3,7⟩
  | 2 => ⟨⟨t6,t18,t9,t1⟩,0,2,3,7⟩
  | 3 => ⟨⟨t2,t9,t7,t1⟩,0,3,1,7⟩
  | 4 => ⟨⟨t2,t16,t11,t1⟩,0,4,1,7⟩
  | 5 => ⟨⟨t2,t9,t11,t1⟩,0,5,1,7⟩
  | 6 => ⟨⟨t12,t3,t7,t24⟩,0,6,1,8⟩
  | 7 => ⟨⟨t2,t1,t7,t9⟩,0,7,1,3⟩
  | 8 => ⟨⟨t2,t24,t7,t22⟩,0,8,1,3⟩
  | 9 => ⟨⟨t15,t24,t7,t9⟩,0,9,1,3⟩
  | 10 => ⟨⟨t15,t1,t20,t22⟩,0,10,1,3⟩
  | 11 => ⟨⟨t2,t24,t20,t22⟩,0,11,1,3⟩
  | 12 => ⟨⟨t2,t1,t7,t22⟩,0,12,1,3⟩
  | _ => ⟨⟨t2,t7,t9,t1⟩,0,1,3,7⟩
theorem pass0 : ∀ j : Edge, check valid 0 j (deck0 j)=true := by decide
def deck1 (j : Edge) : Card := match j.val with
  | 0 => ⟨⟨t7,t2,t9,t1⟩,1,0,3,7⟩
  | 1 => ⟨⟨t7,t2,t9,t1⟩,1,0,3,7⟩
  | 2 => ⟨⟨t19,t23,t9,t1⟩,1,2,3,7⟩
  | 3 => ⟨⟨t7,t9,t2,t1⟩,1,3,0,7⟩
  | 4 => ⟨⟨t11,t16,t2,t1⟩,1,4,0,7⟩
  | 5 => ⟨⟨t7,t9,t2,t1⟩,1,3,0,7⟩
  | 6 => ⟨⟨t7,t3,t12,t24⟩,1,6,0,8⟩
  | 7 => ⟨⟨t7,t1,t2,t9⟩,1,7,0,3⟩
  | 8 => ⟨⟨t7,t24,t2,t22⟩,1,8,0,3⟩
  | 9 => ⟨⟨t7,t24,t15,t9⟩,1,9,0,3⟩
  | 10 => ⟨⟨t20,t1,t15,t22⟩,1,10,0,3⟩
  | 11 => ⟨⟨t7,t24,t2,t22⟩,1,8,0,3⟩
  | 12 => ⟨⟨t7,t1,t2,t22⟩,1,12,0,3⟩
  | _ => ⟨⟨t19,t23,t9,t1⟩,1,2,3,7⟩
theorem pass1 : ∀ j : Edge, check valid 1 j (deck1 j)=true := by decide
def deck2 (j : Edge) : Card := match j.val with
  | 0 => ⟨⟨t18,t6,t9,t1⟩,2,0,3,7⟩
  | 1 => ⟨⟨t23,t19,t9,t1⟩,2,1,3,7⟩
  | 2 => ⟨⟨t18,t6,t9,t1⟩,2,0,3,7⟩
  | 3 => ⟨⟨t18,t9,t6,t1⟩,2,3,0,7⟩
  | 4 => ⟨⟨t14,t16,t4,t1⟩,2,4,0,7⟩
  | 5 => ⟨⟨t14,t9,t4,t1⟩,2,5,0,7⟩
  | 6 => ⟨⟨t14,t16,t4,t1⟩,2,4,0,7⟩
  | 7 => ⟨⟨t18,t1,t6,t9⟩,2,7,0,3⟩
  | 8 => ⟨⟨t18,t24,t6,t22⟩,2,8,0,3⟩
  | 9 => ⟨⟨t14,t24,t17,t16⟩,2,9,0,4⟩
  | 10 => ⟨⟨t5,t1,t6,t22⟩,2,10,0,3⟩
  | 11 => ⟨⟨t14,t24,t4,t3⟩,2,11,0,4⟩
  | 12 => ⟨⟨t5,t1,t6,t22⟩,2,10,0,3⟩
  | _ => ⟨⟨t23,t19,t9,t1⟩,2,1,3,7⟩
theorem pass2 : ∀ j : Edge, check valid 2 j (deck2 j)=true := by decide
def deck3 (j : Edge) : Card := match j.val with
  | 0 => ⟨⟨t9,t2,t7,t1⟩,3,0,1,7⟩
  | 1 => ⟨⟨t9,t7,t2,t1⟩,3,1,0,7⟩
  | 2 => ⟨⟨t9,t18,t6,t1⟩,3,2,0,7⟩
  | 3 => ⟨⟨t9,t2,t7,t1⟩,3,0,1,7⟩
  | 4 => ⟨⟨t14,t18,t2,t1⟩,3,4,0,7⟩
  | 5 => ⟨⟨t9,t7,t2,t1⟩,3,1,0,7⟩
  | 6 => ⟨⟨t9,t2,t7,t1⟩,3,0,1,7⟩
  | 7 => ⟨⟨t9,t1,t2,t7⟩,3,7,0,1⟩
  | 8 => ⟨⟨t22,t24,t2,t7⟩,3,8,0,1⟩
  | 9 => ⟨⟨t9,t24,t15,t7⟩,3,9,0,1⟩
  | 10 => ⟨⟨t22,t1,t15,t20⟩,3,10,0,1⟩
  | 11 => ⟨⟨t22,t24,t2,t20⟩,3,11,0,1⟩
  | 12 => ⟨⟨t9,t1,t2,t7⟩,3,7,0,1⟩
  | _ => ⟨⟨t9,t23,t7,t1⟩,3,13,1,7⟩
theorem pass3 : ∀ j : Edge, check valid 3 j (deck3 j)=true := by decide
def deck4 (j : Edge) : Card := match j.val with
  | 0 => ⟨⟨t16,t2,t11,t1⟩,4,0,1,7⟩
  | 1 => ⟨⟨t16,t11,t2,t1⟩,4,1,0,7⟩
  | 2 => ⟨⟨t16,t14,t4,t1⟩,4,2,0,7⟩
  | 3 => ⟨⟨t18,t14,t2,t1⟩,4,3,0,7⟩
  | 4 => ⟨⟨t16,t2,t11,t1⟩,4,0,1,7⟩
  | 5 => ⟨⟨t16,t2,t11,t1⟩,4,0,1,7⟩
  | 6 => ⟨⟨t18,t11,t4,t1⟩,4,6,0,7⟩
  | 7 => ⟨⟨t16,t1,t2,t11⟩,4,7,0,1⟩
  | 8 => ⟨⟨t3,t24,t2,t0⟩,4,8,0,1⟩
  | 9 => ⟨⟨t16,t24,t15,t11⟩,4,9,0,1⟩
  | 10 => ⟨⟨t3,t1,t15,t11⟩,4,10,0,1⟩
  | 11 => ⟨⟨t3,t24,t2,t11⟩,4,11,0,1⟩
  | 12 => ⟨⟨t3,t1,t2,t0⟩,4,12,0,1⟩
  | _ => ⟨⟨t16,t23,t11,t1⟩,4,13,1,7⟩
theorem pass4 : ∀ j : Edge, check valid 4 j (deck4 j)=true := by decide
def deck5 (j : Edge) : Card := match j.val with
  | 0 => ⟨⟨t9,t2,t11,t1⟩,5,0,1,7⟩
  | 1 => ⟨⟨t9,t11,t2,t1⟩,5,1,0,7⟩
  | 2 => ⟨⟨t9,t14,t4,t1⟩,5,2,0,7⟩
  | 3 => ⟨⟨t7,t14,t2,t1⟩,5,3,0,7⟩
  | 4 => ⟨⟨t9,t2,t11,t1⟩,5,0,1,7⟩
  | 5 => ⟨⟨t9,t2,t11,t1⟩,5,0,1,7⟩
  | 6 => ⟨⟨t7,t11,t4,t1⟩,5,6,0,7⟩
  | 7 => ⟨⟨t9,t1,t2,t11⟩,5,7,0,1⟩
  | 8 => ⟨⟨t22,t24,t2,t0⟩,5,8,0,1⟩
  | 9 => ⟨⟨t9,t24,t15,t11⟩,5,9,0,1⟩
  | 10 => ⟨⟨t22,t1,t15,t11⟩,5,10,0,1⟩
  | 11 => ⟨⟨t22,t24,t2,t11⟩,5,11,0,1⟩
  | 12 => ⟨⟨t22,t1,t2,t0⟩,5,12,0,1⟩
  | _ => ⟨⟨t9,t23,t11,t1⟩,5,13,1,7⟩
theorem pass5 : ∀ j : Edge, check valid 5 j (deck5 j)=true := by decide
def deck6 (j : Edge) : Card := match j.val with
  | 0 => ⟨⟨t3,t12,t7,t24⟩,6,0,1,8⟩
  | 1 => ⟨⟨t3,t7,t12,t24⟩,6,1,0,8⟩
  | 2 => ⟨⟨t16,t18,t4,t1⟩,6,2,0,7⟩
  | 3 => ⟨⟨t3,t12,t7,t24⟩,6,0,1,8⟩
  | 4 => ⟨⟨t16,t18,t4,t1⟩,6,2,0,7⟩
  | 5 => ⟨⟨t11,t7,t4,t1⟩,6,5,0,7⟩
  | 6 => ⟨⟨t3,t12,t7,t24⟩,6,0,1,8⟩
  | 7 => ⟨⟨t16,t1,t4,t18⟩,6,7,0,2⟩
  | 8 => ⟨⟨t3,t24,t12,t7⟩,6,8,0,1⟩
  | 9 => ⟨⟨t3,t24,t12,t7⟩,6,8,0,1⟩
  | 10 => ⟨⟨t3,t1,t17,t5⟩,6,10,0,2⟩
  | 11 => ⟨⟨t3,t24,t12,t20⟩,6,11,0,1⟩
  | 12 => ⟨⟨t3,t1,t12,t7⟩,6,12,0,1⟩
  | _ => ⟨⟨t3,t13,t7,t24⟩,6,13,1,8⟩
theorem pass6 : ∀ j : Edge, check valid 6 j (deck6 j)=true := by decide
def deck7 (j : Edge) : Card := match j.val with
  | 0 => ⟨⟨t1,t2,t7,t9⟩,7,0,1,3⟩
  | 1 => ⟨⟨t1,t7,t2,t9⟩,7,1,0,3⟩
  | 2 => ⟨⟨t1,t18,t6,t9⟩,7,2,0,3⟩
  | 3 => ⟨⟨t1,t9,t2,t7⟩,7,3,0,1⟩
  | 4 => ⟨⟨t1,t16,t2,t11⟩,7,4,0,1⟩
  | 5 => ⟨⟨t1,t9,t2,t11⟩,7,5,0,1⟩
  | 6 => ⟨⟨t1,t16,t4,t18⟩,7,6,0,2⟩
  | 7 => ⟨⟨t1,t2,t7,t9⟩,7,0,1,3⟩
  | 8 => ⟨⟨t3,t16,t2,t7⟩,7,8,0,1⟩
  | 9 => ⟨⟨t10,t23,t7,t9⟩,7,9,1,3⟩
  | 10 => ⟨⟨t3,t9,t6,t14⟩,7,10,0,2⟩
  | 11 => ⟨⟨t1,t16,t2,t11⟩,7,4,0,1⟩
  | 12 => ⟨⟨t1,t9,t2,t7⟩,7,3,0,1⟩
  | _ => ⟨⟨t10,t23,t7,t9⟩,7,9,1,3⟩
theorem pass7 : ∀ j : Edge, check valid 7 j (deck7 j)=true := by decide
def deck8 (j : Edge) : Card := match j.val with
  | 0 => ⟨⟨t24,t2,t7,t22⟩,8,0,1,3⟩
  | 1 => ⟨⟨t24,t7,t2,t22⟩,8,1,0,3⟩
  | 2 => ⟨⟨t24,t18,t6,t22⟩,8,2,0,3⟩
  | 3 => ⟨⟨t24,t22,t2,t7⟩,8,3,0,1⟩
  | 4 => ⟨⟨t24,t3,t2,t0⟩,8,4,0,1⟩
  | 5 => ⟨⟨t24,t22,t2,t0⟩,8,5,0,1⟩
  | 6 => ⟨⟨t24,t3,t12,t7⟩,8,6,0,1⟩
  | 7 => ⟨⟨t16,t3,t2,t7⟩,8,7,0,1⟩
  | 8 => ⟨⟨t24,t2,t7,t22⟩,8,0,1,3⟩
  | 9 => ⟨⟨t16,t22,t12,t7⟩,8,9,0,1⟩
  | 10 => ⟨⟨t20,t7,t6,t22⟩,8,10,0,3⟩
  | 11 => ⟨⟨t20,t18,t2,t22⟩,8,11,0,3⟩
  | 12 => ⟨⟨t24,t2,t7,t22⟩,8,0,1,3⟩
  | _ => ⟨⟨t24,t23,t7,t22⟩,8,13,1,3⟩
theorem pass8 : ∀ j : Edge, check valid 8 j (deck8 j)=true := by decide
def deck9 (j : Edge) : Card := match j.val with
  | 0 => ⟨⟨t24,t15,t7,t9⟩,9,0,1,3⟩
  | 1 => ⟨⟨t24,t7,t15,t9⟩,9,1,0,3⟩
  | 2 => ⟨⟨t24,t14,t17,t16⟩,9,2,0,4⟩
  | 3 => ⟨⟨t24,t9,t15,t7⟩,9,3,0,1⟩
  | 4 => ⟨⟨t24,t16,t15,t11⟩,9,4,0,1⟩
  | 5 => ⟨⟨t24,t9,t15,t11⟩,9,5,0,1⟩
  | 6 => ⟨⟨t24,t16,t12,t7⟩,9,6,0,1⟩
  | 7 => ⟨⟨t23,t10,t7,t9⟩,9,7,1,3⟩
  | 8 => ⟨⟨t24,t16,t12,t7⟩,9,6,0,1⟩
  | 9 => ⟨⟨t24,t15,t7,t9⟩,9,0,1,3⟩
  | 10 => ⟨⟨t24,t9,t15,t11⟩,9,5,0,1⟩
  | 11 => ⟨⟨t22,t16,t12,t11⟩,9,11,0,1⟩
  | 12 => ⟨⟨t22,t9,t12,t7⟩,9,12,0,1⟩
  | _ => ⟨⟨t23,t10,t7,t9⟩,9,7,1,3⟩
theorem pass9 : ∀ j : Edge, check valid 9 j (deck9 j)=true := by decide
def deck10 (j : Edge) : Card := match j.val with
  | 0 => ⟨⟨t1,t15,t20,t22⟩,10,0,1,3⟩
  | 1 => ⟨⟨t1,t20,t15,t22⟩,10,1,0,3⟩
  | 2 => ⟨⟨t1,t5,t6,t22⟩,10,2,0,3⟩
  | 3 => ⟨⟨t1,t22,t15,t20⟩,10,3,0,1⟩
  | 4 => ⟨⟨t1,t3,t15,t11⟩,10,4,0,1⟩
  | 5 => ⟨⟨t1,t22,t15,t11⟩,10,5,0,1⟩
  | 6 => ⟨⟨t1,t3,t17,t5⟩,10,6,0,2⟩
  | 7 => ⟨⟨t9,t3,t6,t14⟩,10,7,0,2⟩
  | 8 => ⟨⟨t7,t20,t6,t22⟩,10,8,0,3⟩
  | 9 => ⟨⟨t1,t22,t15,t11⟩,10,5,0,1⟩
  | 10 => ⟨⟨t1,t15,t20,t22⟩,10,0,1,3⟩
  | 11 => ⟨⟨t1,t15,t20,t22⟩,10,0,1,3⟩
  | 12 => ⟨⟨t1,t5,t6,t22⟩,10,2,0,3⟩
  | _ => ⟨⟨t1,t10,t20,t22⟩,10,13,1,3⟩
theorem pass10 : ∀ j : Edge, check valid 10 j (deck10 j)=true := by decide
def deck11 (j : Edge) : Card := match j.val with
  | 0 => ⟨⟨t24,t2,t20,t22⟩,11,0,1,3⟩
  | 1 => ⟨⟨t24,t20,t2,t22⟩,11,1,0,3⟩
  | 2 => ⟨⟨t24,t14,t4,t3⟩,11,2,0,4⟩
  | 3 => ⟨⟨t24,t22,t2,t20⟩,11,3,0,1⟩
  | 4 => ⟨⟨t24,t3,t2,t11⟩,11,4,0,1⟩
  | 5 => ⟨⟨t24,t22,t2,t11⟩,11,5,0,1⟩
  | 6 => ⟨⟨t24,t3,t12,t20⟩,11,6,0,1⟩
  | 7 => ⟨⟨t24,t3,t2,t11⟩,11,4,0,1⟩
  | 8 => ⟨⟨t24,t20,t2,t22⟩,11,1,0,3⟩
  | 9 => ⟨⟨t16,t22,t12,t11⟩,11,9,0,1⟩
  | 10 => ⟨⟨t24,t2,t20,t22⟩,11,0,1,3⟩
  | 11 => ⟨⟨t24,t2,t20,t22⟩,11,0,1,3⟩
  | 12 => ⟨⟨t18,t5,t2,t22⟩,11,12,0,3⟩
  | _ => ⟨⟨t24,t23,t20,t22⟩,11,13,1,3⟩
theorem pass11 : ∀ j : Edge, check valid 11 j (deck11 j)=true := by decide
def deck12 (j : Edge) : Card := match j.val with
  | 0 => ⟨⟨t1,t2,t7,t22⟩,12,0,1,3⟩
  | 1 => ⟨⟨t1,t7,t2,t22⟩,12,1,0,3⟩
  | 2 => ⟨⟨t1,t18,t6,t22⟩,12,2,0,3⟩
  | 3 => ⟨⟨t1,t22,t2,t7⟩,12,3,0,1⟩
  | 4 => ⟨⟨t1,t3,t2,t0⟩,12,4,0,1⟩
  | 5 => ⟨⟨t1,t22,t2,t0⟩,12,5,0,1⟩
  | 6 => ⟨⟨t1,t3,t12,t7⟩,12,6,0,1⟩
  | 7 => ⟨⟨t9,t3,t2,t7⟩,12,7,0,1⟩
  | 8 => ⟨⟨t1,t2,t7,t22⟩,12,0,1,3⟩
  | 9 => ⟨⟨t9,t22,t12,t7⟩,12,9,0,1⟩
  | 10 => ⟨⟨t5,t7,t6,t22⟩,12,10,0,3⟩
  | 11 => ⟨⟨t5,t18,t2,t22⟩,12,11,0,3⟩
  | 12 => ⟨⟨t1,t2,t7,t22⟩,12,0,1,3⟩
  | _ => ⟨⟨t1,t23,t7,t22⟩,12,13,1,3⟩
theorem pass12 : ∀ j : Edge, check valid 12 j (deck12 j)=true := by decide
def deck13 (j : Edge) : Card := match j.val with
  | 0 => ⟨⟨t23,t7,t9,t1⟩,13,1,3,7⟩
  | 1 => ⟨⟨t23,t7,t9,t1⟩,13,1,3,7⟩
  | 2 => ⟨⟨t19,t18,t9,t1⟩,13,2,3,7⟩
  | 3 => ⟨⟨t23,t9,t7,t1⟩,13,3,1,7⟩
  | 4 => ⟨⟨t23,t16,t11,t1⟩,13,4,1,7⟩
  | 5 => ⟨⟨t23,t9,t11,t1⟩,13,5,1,7⟩
  | 6 => ⟨⟨t13,t3,t7,t24⟩,13,6,1,8⟩
  | 7 => ⟨⟨t23,t1,t7,t9⟩,13,7,1,3⟩
  | 8 => ⟨⟨t23,t24,t7,t22⟩,13,8,1,3⟩
  | 9 => ⟨⟨t10,t24,t7,t9⟩,13,9,1,3⟩
  | 10 => ⟨⟨t10,t1,t20,t22⟩,13,10,1,3⟩
  | 11 => ⟨⟨t23,t24,t20,t22⟩,13,11,1,3⟩
  | 12 => ⟨⟨t23,t1,t7,t22⟩,13,12,1,3⟩
  | _ => ⟨⟨t23,t7,t9,t1⟩,13,1,3,7⟩
theorem pass13 : ∀ j : Edge, check valid 13 j (deck13 j)=true := by decide
theorem supply (i j : Edge) : ∃ u, Ready valid u i j := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 := (by decide : ∀ q : Edge, q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13) i
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact obtainReady valid 0 j _ (pass0 j)
  · exact obtainReady valid 1 j _ (pass1 j)
  · exact obtainReady valid 2 j _ (pass2 j)
  · exact obtainReady valid 3 j _ (pass3 j)
  · exact obtainReady valid 4 j _ (pass4 j)
  · exact obtainReady valid 5 j _ (pass5 j)
  · exact obtainReady valid 6 j _ (pass6 j)
  · exact obtainReady valid 7 j _ (pass7 j)
  · exact obtainReady valid 8 j _ (pass8 j)
  · exact obtainReady valid 9 j _ (pass9 j)
  · exact obtainReady valid 10 j _ (pass10 j)
  · exact obtainReady valid 11 j _ (pass11 j)
  · exact obtainReady valid 12 j _ (pass12 j)
  · exact obtainReady valid 13 j _ (pass13 j)
theorem impossible : DistinguishFails valid := obstruct valid bound supply
#print axioms balanced
#print axioms impossible
end TypeP
namespace TypeK
def valid (f : Label) : Bool := bitRange f && decide (
  f 0+f 1+f 2=0 ∧
  f 0+f 3+f 4=0 ∧
  f 4+f 5+f 6=0 ∧
  f 7+f 8+f 9=0 ∧
  f 8+f 10+f 11=0 ∧
  f 11+f 12+f 13=0 ∧
  f 1+f 9=0 ∧
  f 2+f 13=0 ∧
  f 3+f 10=0 ∧
  f 6+f 7=0 ∧
  f 5+f 12=0)
theorem balanced (f : Label) (h : valid f=true) : Fourteen.K.Balanced f := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10⟩ := h.2
  exact ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10⟩
def t0 (e : Edge) : Int := match e.val with
  | 0 => -1
  | 1 => 1
  | 3 => 1
  | 5 => 1
  | 6 => -1
  | 7 => 1
  | 9 => -1
  | 10 => -1
  | 11 => 1
  | 12 => -1
  | _ => 0
def t1 (e : Edge) : Int := match e.val with
  | 1 => 1
  | 2 => -1
  | 3 => 1
  | 4 => -1
  | 5 => 1
  | 8 => 1
  | 9 => -1
  | 10 => -1
  | 12 => -1
  | 13 => 1
  | _ => 0
def t2 (e : Edge) : Int := match e.val with
  | 0 => -1
  | 1 => 1
  | 3 => 1
  | 8 => 1
  | 9 => -1
  | 10 => -1
  | _ => 0
def t3 (e : Edge) : Int := match e.val with
  | 1 => 1
  | 2 => -1
  | 5 => 1
  | 6 => -1
  | 7 => 1
  | 9 => -1
  | 12 => -1
  | 13 => 1
  | _ => 0
def t4 (e : Edge) : Int := match e.val with
  | 0 => -1
  | 1 => 1
  | 4 => 1
  | 6 => -1
  | 7 => 1
  | 9 => -1
  | _ => 0
def t5 (e : Edge) : Int := match e.val with
  | 1 => 1
  | 2 => -1
  | 8 => 1
  | 9 => -1
  | 11 => -1
  | 13 => 1
  | _ => 0
def t6 (e : Edge) : Int := match e.val with
  | 0 => -1
  | 1 => 1
  | 4 => 1
  | 5 => -1
  | 8 => 1
  | 9 => -1
  | 11 => -1
  | 12 => 1
  | _ => 0
def t7 (e : Edge) : Int := match e.val with
  | 1 => 1
  | 2 => -1
  | 3 => -1
  | 4 => 1
  | 6 => -1
  | 7 => 1
  | 9 => -1
  | 10 => 1
  | 11 => -1
  | 13 => 1
  | _ => 0
def t8 (e : Edge) : Int := match e.val with
  | 3 => 1
  | 4 => -1
  | 5 => 1
  | 10 => -1
  | 11 => 1
  | 12 => -1
  | _ => 0
def t9 (e : Edge) : Int := match e.val with
  | 0 => -1
  | 2 => 1
  | 3 => 1
  | 10 => -1
  | 11 => 1
  | 13 => -1
  | _ => 0
def t10 (e : Edge) : Int := match e.val with
  | 3 => 1
  | 4 => -1
  | 6 => 1
  | 7 => -1
  | 8 => 1
  | 10 => -1
  | _ => 0
def t11 (e : Edge) : Int := match e.val with
  | 0 => -1
  | 2 => 1
  | 3 => 1
  | 5 => -1
  | 6 => 1
  | 7 => -1
  | 8 => 1
  | 10 => -1
  | 12 => 1
  | 13 => -1
  | _ => 0
def t12 (e : Edge) : Int := match e.val with
  | 5 => 1
  | 6 => -1
  | 7 => 1
  | 8 => -1
  | 11 => 1
  | 12 => -1
  | _ => 0
def t13 (e : Edge) : Int := match e.val with
  | 0 => 1
  | 2 => -1
  | 4 => -1
  | 5 => 1
  | 12 => -1
  | 13 => 1
  | _ => 0
def t14 (e : Edge) : Int := match e.val with
  | 0 => -1
  | 2 => 1
  | 4 => 1
  | 6 => -1
  | 7 => 1
  | 8 => -1
  | 11 => 1
  | 13 => -1
  | _ => 0
def t15 (e : Edge) : Int := match e.val with
  | 0 => 1
  | 2 => -1
  | 4 => -1
  | 6 => 1
  | 7 => -1
  | 8 => 1
  | 11 => -1
  | 13 => 1
  | _ => 0
def t16 (e : Edge) : Int := match e.val with
  | 0 => -1
  | 2 => 1
  | 4 => 1
  | 5 => -1
  | 12 => 1
  | 13 => -1
  | _ => 0
def t17 (e : Edge) : Int := match e.val with
  | 5 => -1
  | 6 => 1
  | 7 => -1
  | 8 => 1
  | 11 => -1
  | 12 => 1
  | _ => 0
def t18 (e : Edge) : Int := match e.val with
  | 0 => 1
  | 2 => -1
  | 3 => -1
  | 5 => 1
  | 6 => -1
  | 7 => 1
  | 8 => -1
  | 10 => 1
  | 12 => -1
  | 13 => 1
  | _ => 0
def t19 (e : Edge) : Int := match e.val with
  | 3 => -1
  | 4 => 1
  | 6 => -1
  | 7 => 1
  | 8 => -1
  | 10 => 1
  | _ => 0
def t20 (e : Edge) : Int := match e.val with
  | 0 => 1
  | 2 => -1
  | 3 => -1
  | 10 => 1
  | 11 => -1
  | 13 => 1
  | _ => 0
def t21 (e : Edge) : Int := match e.val with
  | 3 => -1
  | 4 => 1
  | 5 => -1
  | 10 => 1
  | 11 => -1
  | 12 => 1
  | _ => 0
def t22 (e : Edge) : Int := match e.val with
  | 1 => -1
  | 2 => 1
  | 3 => 1
  | 4 => -1
  | 6 => 1
  | 7 => -1
  | 9 => 1
  | 10 => -1
  | 11 => 1
  | 13 => -1
  | _ => 0
def t23 (e : Edge) : Int := match e.val with
  | 0 => 1
  | 1 => -1
  | 4 => -1
  | 5 => 1
  | 8 => -1
  | 9 => 1
  | 11 => 1
  | 12 => -1
  | _ => 0
def t24 (e : Edge) : Int := match e.val with
  | 1 => -1
  | 2 => 1
  | 8 => -1
  | 9 => 1
  | 11 => 1
  | 13 => -1
  | _ => 0
def t25 (e : Edge) : Int := match e.val with
  | 0 => 1
  | 1 => -1
  | 4 => -1
  | 6 => 1
  | 7 => -1
  | 9 => 1
  | _ => 0
def t26 (e : Edge) : Int := match e.val with
  | 1 => -1
  | 2 => 1
  | 5 => -1
  | 6 => 1
  | 7 => -1
  | 9 => 1
  | 12 => 1
  | 13 => -1
  | _ => 0
def t27 (e : Edge) : Int := match e.val with
  | 0 => 1
  | 1 => -1
  | 3 => -1
  | 8 => -1
  | 9 => 1
  | 10 => 1
  | _ => 0
def t28 (e : Edge) : Int := match e.val with
  | 1 => -1
  | 2 => 1
  | 3 => -1
  | 4 => 1
  | 5 => -1
  | 8 => -1
  | 9 => 1
  | 10 => 1
  | 12 => 1
  | 13 => -1
  | _ => 0
def t29 (e : Edge) : Int := match e.val with
  | 0 => 1
  | 1 => -1
  | 3 => -1
  | 5 => -1
  | 6 => 1
  | 7 => -1
  | 9 => 1
  | 10 => 1
  | 11 => -1
  | 12 => 1
  | _ => 0
theorem bound (f : Label) (w : valid f=true) : ∀ e, -1≤f e ∧ f e≤1 := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp w).1
def deck0 (j : Edge) : Card := match j.val with
  | 0 => ⟨⟨t15,t5,t10,t12⟩,0,1,3,5⟩
  | 1 => ⟨⟨t15,t5,t10,t12⟩,0,1,3,5⟩
  | 2 => ⟨⟨t25,t24,t10,t12⟩,0,2,3,5⟩
  | 3 => ⟨⟨t15,t10,t5,t12⟩,0,3,1,5⟩
  | 4 => ⟨⟨t20,t19,t5,t12⟩,0,4,1,5⟩
  | 5 => ⟨⟨t15,t12,t5,t10⟩,0,5,1,3⟩
  | 6 => ⟨⟨t13,t17,t5,t8⟩,0,6,1,3⟩
  | 7 => ⟨⟨t13,t12,t5,t8⟩,0,7,1,3⟩
  | 8 => ⟨⟨t13,t17,t3,t8⟩,0,8,1,3⟩
  | 9 => ⟨⟨t25,t24,t10,t12⟩,0,2,3,5⟩
  | 10 => ⟨⟨t20,t19,t5,t12⟩,0,4,1,5⟩
  | 11 => ⟨⟨t13,t12,t3,t10⟩,0,11,1,3⟩
  | 12 => ⟨⟨t15,t17,t5,t10⟩,0,12,1,3⟩
  | _ => ⟨⟨t15,t5,t10,t12⟩,0,1,3,5⟩
theorem pass0 : ∀ j : Edge, check valid 0 j (deck0 j)=true := by decide
def deck1 (j : Edge) : Card := match j.val with
  | 0 => ⟨⟨t5,t15,t10,t12⟩,1,0,3,5⟩
  | 1 => ⟨⟨t5,t15,t10,t12⟩,1,0,3,5⟩
  | 2 => ⟨⟨t4,t14,t10,t12⟩,1,2,3,5⟩
  | 3 => ⟨⟨t5,t10,t15,t12⟩,1,3,0,5⟩
  | 4 => ⟨⟨t5,t19,t20,t12⟩,1,4,0,5⟩
  | 5 => ⟨⟨t5,t12,t15,t10⟩,1,5,0,3⟩
  | 6 => ⟨⟨t5,t17,t13,t8⟩,1,6,0,3⟩
  | 7 => ⟨⟨t5,t12,t13,t8⟩,1,7,0,3⟩
  | 8 => ⟨⟨t5,t17,t13,t8⟩,1,6,0,3⟩
  | 9 => ⟨⟨t5,t15,t10,t12⟩,1,0,3,5⟩
  | 10 => ⟨⟨t5,t19,t15,t12⟩,1,10,0,5⟩
  | 11 => ⟨⟨t3,t12,t13,t10⟩,1,11,0,3⟩
  | 12 => ⟨⟨t5,t17,t15,t10⟩,1,12,0,3⟩
  | _ => ⟨⟨t5,t15,t10,t12⟩,1,0,3,5⟩
theorem pass1 : ∀ j : Edge, check valid 1 j (deck1 j)=true := by decide
def deck2 (j : Edge) : Card := match j.val with
  | 0 => ⟨⟨t24,t25,t10,t12⟩,2,0,3,5⟩
  | 1 => ⟨⟨t14,t4,t10,t12⟩,2,1,3,5⟩
  | 2 => ⟨⟨t24,t25,t10,t12⟩,2,0,3,5⟩
  | 3 => ⟨⟨t24,t10,t25,t12⟩,2,3,0,5⟩
  | 4 => ⟨⟨t24,t19,t27,t12⟩,2,4,0,5⟩
  | 5 => ⟨⟨t24,t12,t25,t10⟩,2,5,0,3⟩
  | 6 => ⟨⟨t24,t17,t23,t8⟩,2,6,0,3⟩
  | 7 => ⟨⟨t24,t12,t23,t8⟩,2,7,0,3⟩
  | 8 => ⟨⟨t26,t17,t25,t8⟩,2,8,0,3⟩
  | 9 => ⟨⟨t24,t25,t10,t12⟩,2,0,3,5⟩
  | 10 => ⟨⟨t24,t19,t25,t12⟩,2,10,0,5⟩
  | 11 => ⟨⟨t24,t12,t25,t10⟩,2,5,0,3⟩
  | 12 => ⟨⟨t24,t17,t25,t10⟩,2,12,0,3⟩
  | _ => ⟨⟨t24,t25,t10,t12⟩,2,0,3,5⟩
theorem pass2 : ∀ j : Edge, check valid 2 j (deck2 j)=true := by decide
def deck3 (j : Edge) : Card := match j.val with
  | 0 => ⟨⟨t10,t15,t5,t12⟩,3,0,1,5⟩
  | 1 => ⟨⟨t10,t5,t15,t12⟩,3,1,0,5⟩
  | 2 => ⟨⟨t10,t24,t25,t12⟩,3,2,0,5⟩
  | 3 => ⟨⟨t10,t15,t5,t12⟩,3,0,1,5⟩
  | 4 => ⟨⟨t9,t14,t5,t12⟩,3,4,1,5⟩
  | 5 => ⟨⟨t10,t12,t15,t5⟩,3,5,0,1⟩
  | 6 => ⟨⟨t8,t17,t13,t5⟩,3,6,0,1⟩
  | 7 => ⟨⟨t8,t12,t13,t5⟩,3,7,0,1⟩
  | 8 => ⟨⟨t8,t17,t13,t3⟩,3,8,0,1⟩
  | 9 => ⟨⟨t10,t24,t15,t12⟩,3,9,0,5⟩
  | 10 => ⟨⟨t10,t15,t5,t12⟩,3,0,1,5⟩
  | 11 => ⟨⟨t10,t12,t13,t3⟩,3,11,0,1⟩
  | 12 => ⟨⟨t10,t17,t15,t5⟩,3,12,0,1⟩
  | _ => ⟨⟨t10,t5,t25,t12⟩,3,13,0,5⟩
theorem pass3 : ∀ j : Edge, check valid 3 j (deck3 j)=true := by decide
def deck4 (j : Edge) : Card := match j.val with
  | 0 => ⟨⟨t19,t20,t5,t12⟩,4,0,1,5⟩
  | 1 => ⟨⟨t19,t5,t20,t12⟩,4,1,0,5⟩
  | 2 => ⟨⟨t19,t24,t27,t12⟩,4,2,0,5⟩
  | 3 => ⟨⟨t14,t9,t5,t12⟩,4,3,1,5⟩
  | 4 => ⟨⟨t19,t20,t5,t12⟩,4,0,1,5⟩
  | 5 => ⟨⟨t19,t12,t20,t5⟩,4,5,0,1⟩
  | 6 => ⟨⟨t21,t17,t20,t5⟩,4,6,0,1⟩
  | 7 => ⟨⟨t19,t12,t20,t5⟩,4,5,0,1⟩
  | 8 => ⟨⟨t21,t17,t20,t3⟩,4,8,0,1⟩
  | 9 => ⟨⟨t19,t24,t20,t12⟩,4,9,0,5⟩
  | 10 => ⟨⟨t19,t20,t5,t12⟩,4,0,1,5⟩
  | 11 => ⟨⟨t19,t12,t18,t3⟩,4,11,0,1⟩
  | 12 => ⟨⟨t21,t17,t20,t5⟩,4,6,0,1⟩
  | _ => ⟨⟨t19,t5,t27,t12⟩,4,13,0,5⟩
theorem pass4 : ∀ j : Edge, check valid 4 j (deck4 j)=true := by decide
def deck5 (j : Edge) : Card := match j.val with
  | 0 => ⟨⟨t12,t15,t5,t10⟩,5,0,1,3⟩
  | 1 => ⟨⟨t12,t5,t15,t10⟩,5,1,0,3⟩
  | 2 => ⟨⟨t12,t24,t25,t10⟩,5,2,0,3⟩
  | 3 => ⟨⟨t12,t10,t15,t5⟩,5,3,0,1⟩
  | 4 => ⟨⟨t12,t19,t20,t5⟩,5,4,0,1⟩
  | 5 => ⟨⟨t12,t15,t5,t10⟩,5,0,1,3⟩
  | 6 => ⟨⟨t8,t10,t20,t5⟩,5,6,0,1⟩
  | 7 => ⟨⟨t12,t19,t20,t5⟩,5,4,0,1⟩
  | 8 => ⟨⟨t8,t10,t20,t7⟩,5,8,0,1⟩
  | 9 => ⟨⟨t12,t24,t15,t10⟩,5,9,0,3⟩
  | 10 => ⟨⟨t12,t19,t15,t5⟩,5,10,0,1⟩
  | 11 => ⟨⟨t12,t24,t25,t10⟩,5,2,0,3⟩
  | 12 => ⟨⟨t12,t15,t5,t10⟩,5,0,1,3⟩
  | _ => ⟨⟨t12,t5,t25,t10⟩,5,13,0,3⟩
theorem pass5 : ∀ j : Edge, check valid 5 j (deck5 j)=true := by decide
def deck6 (j : Edge) : Card := match j.val with
  | 0 => ⟨⟨t17,t13,t5,t8⟩,6,0,1,3⟩
  | 1 => ⟨⟨t17,t5,t13,t8⟩,6,1,0,3⟩
  | 2 => ⟨⟨t17,t24,t23,t8⟩,6,2,0,3⟩
  | 3 => ⟨⟨t17,t8,t13,t5⟩,6,3,0,1⟩
  | 4 => ⟨⟨t17,t21,t20,t5⟩,6,4,0,1⟩
  | 5 => ⟨⟨t10,t8,t20,t5⟩,6,5,0,1⟩
  | 6 => ⟨⟨t17,t13,t5,t8⟩,6,0,1,3⟩
  | 7 => ⟨⟨t17,t13,t5,t8⟩,6,0,1,3⟩
  | 8 => ⟨⟨t17,t5,t13,t8⟩,6,1,0,3⟩
  | 9 => ⟨⟨t17,t24,t13,t8⟩,6,9,0,3⟩
  | 10 => ⟨⟨t17,t21,t13,t5⟩,6,10,0,1⟩
  | 11 => ⟨⟨t10,t8,t13,t1⟩,6,11,0,1⟩
  | 12 => ⟨⟨t17,t21,t20,t5⟩,6,4,0,1⟩
  | _ => ⟨⟨t17,t5,t23,t8⟩,6,13,0,3⟩
theorem pass6 : ∀ j : Edge, check valid 6 j (deck6 j)=true := by decide
def deck7 (j : Edge) : Card := match j.val with
  | 0 => ⟨⟨t12,t13,t5,t8⟩,7,0,1,3⟩
  | 1 => ⟨⟨t12,t5,t13,t8⟩,7,1,0,3⟩
  | 2 => ⟨⟨t12,t24,t23,t8⟩,7,2,0,3⟩
  | 3 => ⟨⟨t12,t8,t13,t5⟩,7,3,0,1⟩
  | 4 => ⟨⟨t12,t21,t20,t5⟩,7,4,0,1⟩
  | 5 => ⟨⟨t19,t8,t20,t5⟩,7,5,0,1⟩
  | 6 => ⟨⟨t12,t13,t5,t8⟩,7,0,1,3⟩
  | 7 => ⟨⟨t12,t13,t5,t8⟩,7,0,1,3⟩
  | 8 => ⟨⟨t12,t5,t13,t8⟩,7,1,0,3⟩
  | 9 => ⟨⟨t12,t24,t13,t8⟩,7,9,0,3⟩
  | 10 => ⟨⟨t12,t21,t13,t5⟩,7,10,0,1⟩
  | 11 => ⟨⟨t19,t8,t13,t1⟩,7,11,0,1⟩
  | 12 => ⟨⟨t12,t21,t20,t5⟩,7,4,0,1⟩
  | _ => ⟨⟨t12,t5,t23,t8⟩,7,13,0,3⟩
theorem pass7 : ∀ j : Edge, check valid 7 j (deck7 j)=true := by decide
def deck8 (j : Edge) : Card := match j.val with
  | 0 => ⟨⟨t17,t13,t3,t8⟩,8,0,1,3⟩
  | 1 => ⟨⟨t17,t3,t13,t8⟩,8,1,0,3⟩
  | 2 => ⟨⟨t17,t26,t25,t8⟩,8,2,0,3⟩
  | 3 => ⟨⟨t17,t8,t13,t3⟩,8,3,0,1⟩
  | 4 => ⟨⟨t17,t21,t20,t3⟩,8,4,0,1⟩
  | 5 => ⟨⟨t10,t8,t20,t7⟩,8,5,0,1⟩
  | 6 => ⟨⟨t5,t26,t13,t8⟩,8,6,0,3⟩
  | 7 => ⟨⟨t17,t3,t13,t8⟩,8,1,0,3⟩
  | 8 => ⟨⟨t17,t13,t3,t8⟩,8,0,1,3⟩
  | 9 => ⟨⟨t5,t26,t13,t8⟩,8,6,0,3⟩
  | 10 => ⟨⟨t17,t21,t13,t3⟩,8,10,0,1⟩
  | 11 => ⟨⟨t17,t8,t13,t3⟩,8,3,0,1⟩
  | 12 => ⟨⟨t10,t21,t20,t7⟩,8,12,0,1⟩
  | _ => ⟨⟨t17,t3,t25,t8⟩,8,13,0,3⟩
theorem pass8 : ∀ j : Edge, check valid 8 j (deck8 j)=true := by decide
def deck9 (j : Edge) : Card := match j.val with
  | 0 => ⟨⟨t24,t15,t10,t12⟩,9,0,3,5⟩
  | 1 => ⟨⟨t24,t15,t10,t12⟩,9,0,3,5⟩
  | 2 => ⟨⟨t25,t14,t10,t12⟩,9,2,3,5⟩
  | 3 => ⟨⟨t24,t10,t15,t12⟩,9,3,0,5⟩
  | 4 => ⟨⟨t24,t19,t20,t12⟩,9,4,0,5⟩
  | 5 => ⟨⟨t24,t12,t15,t10⟩,9,5,0,3⟩
  | 6 => ⟨⟨t24,t17,t13,t8⟩,9,6,0,3⟩
  | 7 => ⟨⟨t24,t12,t13,t8⟩,9,7,0,3⟩
  | 8 => ⟨⟨t24,t17,t13,t8⟩,9,6,0,3⟩
  | 9 => ⟨⟨t24,t15,t10,t12⟩,9,0,3,5⟩
  | 10 => ⟨⟨t24,t19,t15,t12⟩,9,10,0,5⟩
  | 11 => ⟨⟨t26,t12,t13,t10⟩,9,11,0,3⟩
  | 12 => ⟨⟨t24,t17,t15,t10⟩,9,12,0,3⟩
  | _ => ⟨⟨t24,t15,t10,t12⟩,9,0,3,5⟩
theorem pass9 : ∀ j : Edge, check valid 9 j (deck9 j)=true := by decide
def deck10 (j : Edge) : Card := match j.val with
  | 0 => ⟨⟨t19,t15,t5,t12⟩,10,0,1,5⟩
  | 1 => ⟨⟨t19,t5,t15,t12⟩,10,1,0,5⟩
  | 2 => ⟨⟨t19,t24,t25,t12⟩,10,2,0,5⟩
  | 3 => ⟨⟨t19,t15,t5,t12⟩,10,0,1,5⟩
  | 4 => ⟨⟨t20,t14,t5,t12⟩,10,4,1,5⟩
  | 5 => ⟨⟨t19,t12,t15,t5⟩,10,5,0,1⟩
  | 6 => ⟨⟨t21,t17,t13,t5⟩,10,6,0,1⟩
  | 7 => ⟨⟨t21,t12,t13,t5⟩,10,7,0,1⟩
  | 8 => ⟨⟨t21,t17,t13,t3⟩,10,8,0,1⟩
  | 9 => ⟨⟨t19,t24,t15,t12⟩,10,9,0,5⟩
  | 10 => ⟨⟨t19,t15,t5,t12⟩,10,0,1,5⟩
  | 11 => ⟨⟨t19,t12,t13,t3⟩,10,11,0,1⟩
  | 12 => ⟨⟨t19,t17,t15,t5⟩,10,12,0,1⟩
  | _ => ⟨⟨t19,t5,t25,t12⟩,10,13,0,5⟩
theorem pass10 : ∀ j : Edge, check valid 10 j (deck10 j)=true := by decide
def deck11 (j : Edge) : Card := match j.val with
  | 0 => ⟨⟨t12,t13,t3,t10⟩,11,0,1,3⟩
  | 1 => ⟨⟨t12,t3,t13,t10⟩,11,1,0,3⟩
  | 2 => ⟨⟨t12,t26,t25,t10⟩,11,2,0,3⟩
  | 3 => ⟨⟨t12,t10,t13,t3⟩,11,3,0,1⟩
  | 4 => ⟨⟨t12,t19,t18,t3⟩,11,4,0,1⟩
  | 5 => ⟨⟨t24,t3,t25,t10⟩,11,5,0,3⟩
  | 6 => ⟨⟨t8,t10,t13,t1⟩,11,6,0,1⟩
  | 7 => ⟨⟨t8,t19,t13,t1⟩,11,7,0,1⟩
  | 8 => ⟨⟨t12,t10,t13,t3⟩,11,3,0,1⟩
  | 9 => ⟨⟨t12,t26,t13,t10⟩,11,9,0,3⟩
  | 10 => ⟨⟨t12,t19,t13,t3⟩,11,10,0,1⟩
  | 11 => ⟨⟨t12,t13,t3,t10⟩,11,0,1,3⟩
  | 12 => ⟨⟨t12,t26,t25,t10⟩,11,2,0,3⟩
  | _ => ⟨⟨t24,t3,t25,t10⟩,11,5,0,3⟩
theorem pass11 : ∀ j : Edge, check valid 11 j (deck11 j)=true := by decide
def deck12 (j : Edge) : Card := match j.val with
  | 0 => ⟨⟨t17,t15,t5,t10⟩,12,0,1,3⟩
  | 1 => ⟨⟨t17,t5,t15,t10⟩,12,1,0,3⟩
  | 2 => ⟨⟨t17,t24,t25,t10⟩,12,2,0,3⟩
  | 3 => ⟨⟨t17,t10,t15,t5⟩,12,3,0,1⟩
  | 4 => ⟨⟨t17,t19,t20,t5⟩,12,4,0,1⟩
  | 5 => ⟨⟨t17,t15,t5,t10⟩,12,0,1,3⟩
  | 6 => ⟨⟨t21,t10,t20,t5⟩,12,6,0,1⟩
  | 7 => ⟨⟨t17,t19,t20,t5⟩,12,4,0,1⟩
  | 8 => ⟨⟨t21,t10,t20,t7⟩,12,8,0,1⟩
  | 9 => ⟨⟨t17,t24,t15,t10⟩,12,9,0,3⟩
  | 10 => ⟨⟨t17,t19,t15,t5⟩,12,10,0,1⟩
  | 11 => ⟨⟨t17,t24,t25,t10⟩,12,2,0,3⟩
  | 12 => ⟨⟨t17,t15,t5,t10⟩,12,0,1,3⟩
  | _ => ⟨⟨t17,t5,t25,t10⟩,12,13,0,3⟩
theorem pass12 : ∀ j : Edge, check valid 12 j (deck12 j)=true := by decide
def deck13 (j : Edge) : Card := match j.val with
  | 0 => ⟨⟨t5,t25,t10,t12⟩,13,0,3,5⟩
  | 1 => ⟨⟨t15,t4,t10,t12⟩,13,1,3,5⟩
  | 2 => ⟨⟨t5,t25,t10,t12⟩,13,0,3,5⟩
  | 3 => ⟨⟨t5,t10,t25,t12⟩,13,3,0,5⟩
  | 4 => ⟨⟨t5,t19,t27,t12⟩,13,4,0,5⟩
  | 5 => ⟨⟨t5,t12,t25,t10⟩,13,5,0,3⟩
  | 6 => ⟨⟨t5,t17,t23,t8⟩,13,6,0,3⟩
  | 7 => ⟨⟨t5,t12,t23,t8⟩,13,7,0,3⟩
  | 8 => ⟨⟨t3,t17,t25,t8⟩,13,8,0,3⟩
  | 9 => ⟨⟨t5,t25,t10,t12⟩,13,0,3,5⟩
  | 10 => ⟨⟨t5,t19,t25,t12⟩,13,10,0,5⟩
  | 11 => ⟨⟨t5,t12,t25,t10⟩,13,5,0,3⟩
  | 12 => ⟨⟨t5,t17,t25,t10⟩,13,12,0,3⟩
  | _ => ⟨⟨t5,t25,t10,t12⟩,13,0,3,5⟩
theorem pass13 : ∀ j : Edge, check valid 13 j (deck13 j)=true := by decide
theorem supply (i j : Edge) : ∃ u, Ready valid u i j := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 := (by decide : ∀ q : Edge, q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13) i
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact obtainReady valid 0 j _ (pass0 j)
  · exact obtainReady valid 1 j _ (pass1 j)
  · exact obtainReady valid 2 j _ (pass2 j)
  · exact obtainReady valid 3 j _ (pass3 j)
  · exact obtainReady valid 4 j _ (pass4 j)
  · exact obtainReady valid 5 j _ (pass5 j)
  · exact obtainReady valid 6 j _ (pass6 j)
  · exact obtainReady valid 7 j _ (pass7 j)
  · exact obtainReady valid 8 j _ (pass8 j)
  · exact obtainReady valid 9 j _ (pass9 j)
  · exact obtainReady valid 10 j _ (pass10 j)
  · exact obtainReady valid 11 j _ (pass11 j)
  · exact obtainReady valid 12 j _ (pass12 j)
  · exact obtainReady valid 13 j _ (pass13 j)
theorem impossible : DistinguishFails valid := obstruct valid bound supply
#print axioms balanced
#print axioms impossible
end TypeK
end Fourteen.Game
set_option autoImplicit false
namespace Fourteen.Distance
open Residue
theorem line (a b d : Int) (ha : 1≤a) (hb : 1≤b)
    (p : a≤2*b) (q : b≤2*a) (hd : 1≤d) (hu : d≤3) :
    d*(a+b)≤2*(a*b)+d*(d-1) := by
  have u := Int.mul_le_mul_of_nonneg_right ha (show 0≤b by omega)
  have v := Int.mul_le_mul_of_nonneg_left hb (show 0≤a by omega)
  have w := Int.mul_nonneg (show 0≤a-1 by omega) (show 0≤b-1 by omega)
  simp only [Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one] at w
  have t : d=1 ∨ d=2 ∨ d=3 := by omega
  rcases t with t|t|t <;> rw [t]
  · omega
  · omega
  by_cases r : a=1
  · rw [r,Int.one_mul];omega
  by_cases s : b=1
  · rw [s,Int.mul_one];omega
  have z := Int.mul_nonneg (show 0≤a-2 by omega) (show 0≤b-2 by omega)
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm a 2] at z;omega
theorem aggregate {V : Type} (L : List V) (a b d : V → Int) (s t R : Int)
    (localData : ∀ v ∈ L, 1≤a v ∧ 1≤b v ∧ a v≤2*b v ∧ b v≤2*a v ∧ 1≤d v ∧ d v≤3)
    (coverage : S L (fun v => d v*(a v+b v))=10*(s+t))
    (pairs : S L (fun v => a v*b v)≤s*t)
    (repeats : S L (fun v => d v*(d v-1))≤2*R) :
    10*(s+t)≤2*(s*t)+2*R := by
  have h := mono L (fun v => d v*(a v+b v)) (fun v => 2*(a v*b v)+d v*(d v-1)) (by
    intro v hv;obtain ⟨u,w,x,y,z,h⟩ := localData v hv
    exact line _ _ _ u w x y z h)
  rw [coverage,add,scale] at h;omega
theorem lowerP (s t : Int) (h : 5≤s) (e : s=t)
    (b : 10*(s+t)≤2*(s*t)+2*5) : 20≤s+t := by
  subst t;apply Classical.byContradiction;intro r
  have y := Int.mul_nonneg (show 0≤s-5 by omega) (show 0≤9-s by omega)
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm s 9] at y;omega
theorem lowerK (s t : Int) (h : 4≤s) (j : 4≤t)
    (b : 10*(s+t)≤2*(s*t)+2*15) : 17≤s+t := by
  apply Classical.byContradiction;intro r
  have x := Int.mul_nonneg (show 0≤s+t-8 by omega) (show 0≤16-(s+t) by omega)
  have y : 0≤(s-t)*(s-t) := by
    rcases Int.le_total 0 (s-t) with e|e
    · exact Int.mul_nonneg e e
    exact Int.mul_nonneg_of_nonpos_of_nonpos e e
  simp only [Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add,Int.mul_comm t s,
    Int.mul_comm s 16,Int.mul_comm t 16] at x y;omega
#print axioms aggregate
#print axioms lowerP
#print axioms lowerK
end Fourteen.Distance
