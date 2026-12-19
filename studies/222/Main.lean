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

variable {P H : Type}
structure Dual (V P H : Type) where
  v : Universe V
  p : Universe P
  h : Universe H
  B : V → P → Int
  C : V → H → Int
  R : H → P → Int
  wb : ∀ i, S p.ls (B i)=8
  wc : ∀ i, S h.ls (C i)=8
  sectionB : ∀ i y, S p.ls (fun x => R y x*B i x)=1+7*C i y
  sectionC : ∀ i x, S h.ls (fun y => R y x*C i y)=1+7*B i x
namespace Dual
variable (g : Dual V P H)
def response (u : Universe V) (A : V → P → Int) (f : V → Int) (x : P) :=
  S u.ls (fun i => A i x*f i)
theorem transport (u : Universe V) (p : Universe P) (B : V → P → Int)
    (r : P → Int) (c f : V → Int)
    (e : ∀ i, S p.ls (fun x => r x*B i x)=1+7*c i) :
    S p.ls (fun x => r x*response u B f x) =
    S u.ls f+7*S u.ls (fun i => c i*f i) := by
  unfold response
  simp only [← scale,← Int.mul_assoc]
  rw [swap];simp only [right,e];simp only [Int.add_mul,Int.one_mul,Int.mul_assoc,add,scale]
theorem forward (f : V → Int) (y : H) :
    S g.p.ls (fun x => g.R y x*response g.v g.B f x) =
    S g.v.ls f+7*response g.v g.C f y :=
  transport _ _ _ _ _ _ (fun i => g.sectionB i y)
theorem backward (f : V → Int) (x : P) :
    S g.h.ls (fun y => g.R y x*response g.v g.C f y) =
    S g.v.ls f+7*response g.v g.B f x :=
  transport _ _ _ _ _ _ (fun i => g.sectionC i x)
theorem equivalent (f t : V → Int) (a : S g.v.ls f=S g.v.ls t) :
    response g.v g.B f=response g.v g.B t ↔ response g.v g.C f=response g.v g.C t := by
  constructor
  · intro e;funext y
    have r := g.forward f y;rw [e,g.forward,a] at r;omega
  · intro e;funext x
    have r := g.backward f x;rw [e,g.backward,a] at r;omega
theorem weight (u : Universe V) (p : Universe P) (B : V → P → Int)
    (h : ∀ i, S p.ls (B i)=8) (f : V → Int) :
    S p.ls (response u B f)=8*S u.ls f := by
  unfold response;rw [swap];simp only [right,h,scale]
theorem unconditional (f t : V → Int) :
    response g.v g.B f=response g.v g.B t ↔ response g.v g.C f=response g.v g.C t := by
  by_cases e : S g.v.ls f=S g.v.ls t
  · exact g.equivalent f t e
  constructor
  · intro r;have q := congrArg (S g.p.ls) r;rw [weight _ _ _ g.wb,weight _ _ _ g.wb] at q;omega
  · intro r;have q := congrArg (S g.h.ls) r;rw [weight _ _ _ g.wc,weight _ _ _ g.wc] at q;omega
theorem gram (i j : V) :
    S g.p.ls (fun x => g.B i x*g.B j x)=S g.h.ls (fun y => g.C i y*g.C j y) := by
  have q := swap g.h.ls g.p.ls (fun y x => (g.R y x*g.B j x)*g.C i y)
  have s : ∀ y x, g.R y x*g.B j x*g.C i y=g.R y x*g.C i y*g.B j x := by
    intro y x;rw [Int.mul_assoc,Int.mul_comm (g.B j x),← Int.mul_assoc]
  simp only [right,g.sectionB] at q
  simp only [s,right,g.sectionC] at q
  simp only [Int.add_mul,Int.one_mul,Int.mul_assoc,add,scale,g.wb,g.wc] at q
  have r : ∀ y, g.C i y*g.C j y=g.C j y*g.C i y := fun y => Int.mul_comm _ _
  simp only [r];omega
theorem energy (u : Universe V) (p : Universe P) (B : V → P → Int) (f : V → Int) :
    S p.ls (fun x => response u B f x*response u B f x) =
    S u.ls (fun i => S u.ls (fun j => S p.ls (fun x => B i x*B j x)*(f i*f j))) := by
  unfold response
  have m : ∀ x i j, B i x*f i*(B j x*f j)=B i x*B j x*(f i*f j) := by
    intro x i j;rw [Int.mul_assoc,Int.mul_left_comm (f i),← Int.mul_assoc]
  have n : ∀ x, S u.ls (fun i => B i x*f i)*S u.ls (fun i => B i x*f i) =
      S u.ls (fun i => S u.ls (fun j => B i x*B j x*(f i*f j))) := by
    intro x;rw [← right];simp only [← scale,m]
  simp only [n];rw [swap]
  apply congrArg (S u.ls);funext i;rw [swap];simp only [right]
theorem isometry (f : V → Int) :
    S g.p.ls (fun x => response g.v g.B f x*response g.v g.B f x) =
    S g.h.ls (fun y => response g.v g.C f y*response g.v g.C f y) := by
  rw [energy,energy];simp only [g.gram]
end Dual
#print axioms Dual.unconditional
#print axioms Dual.isometry
namespace Dual
variable (g : Dual V P H)
def contact (p : Universe P) (B : V → P → Int) (i j : V) :=
  S p.ls (fun x => B i x*B j x)
def remainder (u : Universe V) (p : Universe P) (B : V → P → Int)
    (A : V → V → Int) (i j : V) :=
  56*eqI i j+1-(prod u A A i j+A i j+contact p B i j)
def cover (u : Universe V) (B : V → P → Int) (A : V → V → Int) :=
  ∀ i x, B i x + S u.ls (fun j => A i j*B j x)=1
theorem residual (A : V → V → Int) :
    remainder g.v g.p g.B A=remainder g.v g.h g.C A := by
  funext i j;unfold remainder contact;rw [g.gram]
theorem stars (A : V → V → Int) (d : ∀ i, S g.v.ls (A i)=49)
    (row : ∀ y, S g.p.ls (g.R y)=57)
    (col : ∀ x, S g.h.ls (fun y => g.R y x)=57) :
    cover g.v g.B A ↔ cover g.v g.C A := by
  let f := fun i j => eqI i j + A i j
  have weight : ∀ i, S g.v.ls (f i)=50 := by
    intro i;unfold f;rw [add,deltaOne,d];decide
  have test : ∀ (T : Type) (B : V → T → Int),
      cover g.v B A ↔ ∀ i x, response g.v B (f i) x=1 := by
    intro T B
    have h : ∀ i x, response g.v B (f i) x=B i x+S g.v.ls (fun j => A i j*B j x) := by
      intro i x;unfold response f
      have e : ∀ j, B j x*(eqI i j+A i j)=eqI i j*B j x+A i j*B j x := by
        intro j;rw [Int.mul_comm,Int.add_mul]
      simp only [e,add,delta]
    simp only [h,cover]
  rw [test,test];constructor
  · intro a i y
    have r := g.forward (f i) y
    simp only [a,Int.mul_one,row,weight] at r;omega
  · intro a i x
    have r := g.backward (f i) x
    simp only [a,Int.mul_one,col,weight] at r;omega
def rowLaw (u : Universe V) (B : V → P → Int) :=
  ∀ x y, S u.ls (fun i => B i x*B i y)=56*eqI x y+1
def complete (u : Universe V) (p : Universe P) (B : V → P → Int) (A : V → V → Int) :=
  rowLaw u B ∧ cover u B A ∧ ∀ i j, remainder u p B A i j=0
theorem twoCompletions (A : V → V → Int) (d : ∀ i, S g.v.ls (A i)=49)
    (row : ∀ y, S g.p.ls (g.R y)=57)
    (col : ∀ x, S g.h.ls (fun y => g.R y x)=57)
    (pb : rowLaw g.v g.B) (pc : rowLaw g.v g.C) :
    complete g.v g.p g.B A ↔ complete g.v g.h g.C A := by
  unfold complete;rw [g.stars A d row col,g.residual];simp only [pb,pc]
theorem samePartition {R : Type} (A : V → V → Int) (parent : V → R) (Z : V → Prop) :
    (∀ i j, Z i → Z j → remainder g.v g.p g.B A i j=eqI (parent i) (parent j)) ↔
    (∀ i j, Z i → Z j → remainder g.v g.h g.C A i j=eqI (parent i) (parent j)) := by
  rw [g.residual]
end Dual
#print axioms Dual.twoCompletions
#print axioms Dual.samePartition

namespace Dual
variable (g : Dual V P H)
theorem flag (pb : rowLaw g.v g.B) (col : ∀ x, S g.v.ls (fun i => g.B i x)=57)
    (row : ∀ y, S g.p.ls (g.R y)=57) (x : P) (y : H) :
    S g.v.ls (fun i => g.C i y*g.B i x)=8*g.R y x := by
  have e := g.forward (fun i => g.B i x) y
  have c : ∀ w, response g.v g.B (fun i => g.B i x) w=56*eqI x w+1 := by
    intro w;unfold response
    have r := pb x w;simpa only [Int.mul_comm] using r
  have l : ∀ w, g.R y w*(56*eqI x w+1)=56*(eqI x w*g.R y w)+g.R y w := by
    intro w;rw [Int.mul_add,Int.mul_one,Int.mul_left_comm,Int.mul_comm (g.R y w)]
  simp only [c,l,add,scale,delta,row,col] at e
  simp only [response] at e;omega
theorem distinct (pb : rowLaw g.v g.B) (col : ∀ x, S g.v.ls (fun i => g.B i x)=57)
    (row : ∀ y, S g.p.ls (g.R y)=57) (x : P) (y : H) :
    (fun i => g.C i y)≠(fun i => g.B i x) := by
  intro e
  have q := g.flag pb col row x y
  have w : ∀ i, g.C i y=g.B i x := fun i => congrFun e i
  unfold rowLaw at pb; simp only [w,pb,eqI,if_true] at q
  omega
theorem simultaneous (A : V → V → Int) (d : ∀ i, S g.v.ls (A i)=49)
    (row : ∀ y, S g.p.ls (g.R y)=57)
    (col : ∀ x, S g.h.ls (fun y => g.R y x)=57)
    (pencil : ∀ x, S g.v.ls (fun i => g.B i x)=57)
    (pc : rowLaw g.v g.C) (valid : complete g.v g.p g.B A) :
    complete g.v g.h g.C A ∧
    ∀ x y, (fun i => g.C i y)≠(fun i => g.B i x) :=
  ⟨(g.twoCompletions A d row col valid.1 pc).mp valid,g.distinct valid.1 pencil row⟩
end Dual
#print axioms Dual.flag
#print axioms Dual.simultaneous
namespace Comparison
def val (u : Universe V) (A : V → V → Int) (i : V) := S u.ls (A i)
def bc (u : Universe V) (C : V → W → Int) (w : W) := S u.ls (fun i => C i w)
def sq (u : Universe V) (C : V → W → Int) (L : List W) :=
  S L (fun w => bc u C w * bc u C w)
structure Pair (V W : Type) where
  u : Universe V
  nonempty : 0 < u.ls.length
  A : V → V → Int
  B : V → V → Int
  C : V → W → Int
  pts : List W
  front : List W
  parents : List W
  rest : List W
  pc : pts.length=392
  fc : front.length=448
  rc : parents.length=49
  zc : rest.length+u.ls.length=2352
  ab : ∀ i j, A i j=0 ∨ A i j=1
  bb : ∀ i j, B i j=0 ∨ B i j=1
  cb : ∀ i w, C i w=0 ∨ C i w=1
  sa : ∀ i j, A i j=A j i
  sb : ∀ i j, B i j=B j i
  changed : ∀ i, A i≠B i
  pa : ∀ i, S pts (C i)=8
  fa : ∀ i, S front (C i)=8
  ra : ∀ i, S parents (C i)=1
  za : ∀ i, S rest (C i) + val u A i = 40
  equal : ∀ i, S u.ls (A i)=S u.ls (B i)
  mixed : ∀ i w, S u.ls (fun j => A i j*C j w)=S u.ls (fun j => B i j*C j w)
  path : ∀ i j, S u.ls (fun k => A i k*A j k)+A i j+
    S (pts++front++parents++rest) (fun w => C i w*C j w)=56*eqI i j+1
namespace Pair
variable (p : Pair V W)
def out := p.pts++p.front++p.parents++p.rest
def m := (p.u.ls.length:Int)
def d (i : V) := S p.u.ls (p.A i)
def loss (i j : V) := p.A i j*(1-p.B i j)
def gain (i j : V) := p.B i j*(1-p.A i j)
def t (i : V) := S p.u.ls (p.loss i)
def mass := S p.u.ls p.d
def energy := S p.u.ls (fun i => p.d i*p.d i)
theorem app (l r : List W) (f : W → Int) : S (l++r) f=S l f+S r f := by
  induction l with
  | nil => simp [S]
  | cons i l h => change f i + S (l++r) f=f i + S l f+S r f;rw [h,Int.add_assoc]
theorem ext (i : V) : S p.out (p.C i) = 57-p.d i := by
  unfold out;simp only [app,p.pa,p.fa,p.ra]
  have h : S p.rest (p.C i)+p.d i=40 := p.za i
  omega
theorem limit (i : V) : p.d i≤40 := by
  have h : S p.rest (p.C i)+p.d i=40 := p.za i
  have := nn p.rest (p.C i) (by intro w _;have := p.cb i w;omega)
  omega
theorem bal (i : V) (f : V → Int) (h : S p.u.ls (fun j => p.A i j*f j)=
    S p.u.ls (fun j => p.B i j*f j)) :
    S p.u.ls (fun j => p.loss i j*f j)=S p.u.ls (fun j => p.gain i j*f j) := by
  have eq : (fun j => p.loss i j*f j-p.gain i j*f j) =
      (fun j => p.A i j*f j-p.B i j*f j) := by
    funext j;unfold loss gain
    rcases p.ab i j with a|a <;> rcases p.bb i j with b|b <;> simp [a,b]
  have r := congrArg (S p.u.ls) eq;rw [sub,sub,h] at r;omega
theorem gainSum (i : V) : S p.u.ls (p.gain i)=p.t i := by
  have z := p.bal i (fun _ => 1) (by simpa using p.equal i)
  simpa only [Int.mul_one,t] using z.symm
theorem lb (i j : V) : p.loss i j=0 ∨ p.loss i j=1 := by
  unfold loss;rcases p.ab i j with a|a <;> rcases p.bb i j with b|b <;> simp [a,b]
theorem gb (i j : V) : p.gain i j=0 ∨ p.gain i j=1 := by
  unfold gain;rcases p.ab i j with a|a <;> rcases p.bb i j with b|b <;> simp [a,b]
theorem exist (i : V) : ∃ j, p.loss i j=1 := by
  apply Classical.byContradiction;intro n
  apply p.changed i
  apply extSum p.u _ _ _ (p.equal i)
  intro j
  have r : p.loss i j≠1 := fun h => n ⟨j,h⟩
  unfold loss at r
  rcases p.ab i j with a|a <;> rcases p.bb i j with b|b <;> simp [a,b] at r ⊢
theorem simple (i j : V) (n : i≠j) :
    S p.out (fun w => p.C i w*p.C j w) ≤ 1 := by
  have z := p.path i j;rw [show eqI i j=0 from if_neg n] at z
  have := nn p.u.ls (fun k => p.A i k*p.A j k) (by
    intro k _;rcases p.ab i k with a|a <;> rcases p.ab j k with b|b <;> simp [a,b])
  have := p.ab i j;unfold out;omega
theorem price (i j : V) (e : p.loss i j=1) : 57≤p.t i+p.d j := by
  have r := mono p.out (fun w => p.C j w*p.C j w)
    (fun w => p.C j w*S p.u.ls (fun k => p.gain i k*p.C k w)) (by
      intro w _;exact Int.mul_le_mul_of_nonneg_left (by
        have b := p.bal i (fun k => p.C k w) (p.mixed i w)
        have l := term p.u.ls (fun k => p.loss i k*p.C k w) (by
          intro k _;rcases p.lb i k with a|a <;> rcases p.cb k w with c|c <;> simp [a,c]) j (p.u.all j)
        rw [b] at l;simpa [e] using l) (by have := p.cb j w;omega))
  have same : (fun w => p.C j w*p.C j w)=p.C j := by
    funext w;rcases p.cb j w with a|a <;> simp [a]
  have comm : ∀ w k, p.C j w*(p.gain i k*p.C k w)=p.gain i k*(p.C j w*p.C k w) :=
    fun _ _ => Int.mul_left_comm _ _ _
  rw [same,p.ext] at r
  simp only [← scale,comm] at r
  rw [swap] at r;simp only [scale] at r
  have up := mono p.u.ls (fun k => p.gain i k*S p.out (fun w => p.C j w*p.C k w)) (p.gain i) (by
    intro k _
    rcases p.gb i k with a|a
    · simp [a]
    have d : j≠k := by
      intro q;subst k;unfold gain at a;unfold loss at e
      rcases p.ab i j with b|b <;> simp [b] at a e
    simpa only [a,Int.one_mul] using p.simple j k d)
  rw [p.gainSum] at up;omega
theorem bounds (i : V) : 17 ≤ p.t i ∧ p.t i ≤ p.d i ∧ p.d i ≤ 40 := by
  obtain ⟨j,e⟩ := p.exist i
  have := p.price i j e;have := p.limit j
  refine ⟨by omega,?_,p.limit i⟩
  apply mono;intro k _
  unfold loss;rcases p.ab i k with a|a <;> rcases p.bb i k with b|b <;> simp [a,b]
theorem surplus : 0 ≤ S p.u.ls (fun i => p.t i*(p.t i+p.d i-57)) := by
  have h := nn p.u.ls (fun i => S p.u.ls (fun j =>
      p.loss i j*(p.t i-57)+p.loss j i*p.d j)) (by
    intro i _;apply nn;intro j _
    have s : p.loss j i=p.loss i j := by unfold loss;rw [p.sa j i,p.sb j i]
    rw [s];rcases p.lb i j with r|r
    · simp [r]
    · have := p.price i j r;rw [r];omega)
  simp only [add,right] at h
  rw [swap p.u.ls p.u.ls (fun i j => p.loss j i*p.d j)] at h
  simp only [right] at h
  have q : ∀ i, p.t i*(p.t i+p.d i-57)=p.t i*(p.t i-57)+p.t i*p.d i := by
    intro i;rw [show p.t i+p.d i-57=p.t i-57+p.d i by omega,Int.mul_add]
  simp only [q,add];exact h
theorem columnTotal (l : List W) : S l (bc p.u p.C)=S p.u.ls (fun i => S l (p.C i)) := by
  unfold bc;rw [swap]
theorem sizes :
    S p.pts (bc p.u p.C)=8*p.m ∧ S p.front (bc p.u p.C)=8*p.m ∧
    S p.parents (bc p.u p.C)=p.m ∧ S p.rest (bc p.u p.C)=40*p.m-p.mass := by
  have q : ∀ i, S p.rest (p.C i)=40-p.d i := by
    intro i;have h : S p.rest (p.C i)+p.d i=40 := p.za i;omega
  simp only [p.columnTotal,p.pa,p.fa,p.ra,q,sub,constant,m,mass]
  omega
theorem gram :
    p.energy + p.mass + sq p.u p.C p.pts + sq p.u p.C p.front +
    sq p.u p.C p.parents + sq p.u p.C p.rest = p.m*(p.m+56) := by
  have h := congrArg (S p.u.ls) (funext fun i =>
    congrArg (S p.u.ls) (funext fun j => p.path i j))
  have c : ∀ k, S p.u.ls (fun j => p.A j k)=p.d k := by
    intro k;exact congrArg _ (funext fun j => p.sa j k)
  have one : ∀ i, S p.u.ls (eqI i)=1 := deltaOne p.u
  have inner : ∀ i, S p.u.ls (fun j => S p.u.ls (fun k => p.A i k*p.A j k)) =
      S p.u.ls (fun k => p.A i k*p.d k) := by
    intro i;rw [swap];simp only [scale,c]
  have outer : ∀ i, S p.u.ls (fun j => S p.out (fun w => p.C i w*p.C j w)) =
      S p.out (fun w => p.C i w*bc p.u p.C w) := by
    intro i;rw [swap];simp only [scale,bc]
  unfold out at outer
  simp only [add,inner,outer,scale,one,constant] at h
  rw [swap p.u.ls p.u.ls (fun i k => p.A i k*p.d k),
    swap p.u.ls _ (fun i w => p.C i w*bc p.u p.C w)] at h
  simp only [right,c,app,bc] at h
  unfold energy mass sq m
  simp only [Int.mul_add,Int.mul_one,bc] at h ⊢
  unfold d at h ⊢
  omega
theorem step (x l : Int) : (2*l+1)*x-l*(l+1) ≤ x*x := by
  have h : 0≤(x-l)*(x-l-1) := by
    by_cases a : x≤l
    · have := Int.mul_nonneg (show 0≤l-x by omega) (show 0≤l+1-x by omega)
      simp only [Int.sub_mul,Int.mul_sub,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul] at this ⊢;omega
    · exact Int.mul_nonneg (by omega) (by omega)
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul,Int.mul_assoc] at h ⊢
  rw [Int.mul_comm x l] at h;omega
def line (a n s : Int) := (2*a+1)*s-n*(a*(a+1))
theorem tangent (l : List W) (a : Int) :
    line a l.length (S l (bc p.u p.C)) ≤ sq p.u p.C l := by
  have h := mono l (fun w => (2*a+1)*bc p.u p.C w-a*(a+1))
    (fun w => bc p.u p.C w*bc p.u p.C w) (fun w _ => step _ _)
  rw [sub,scale,constant] at h;exact h
theorem census (a b c e : Int) :
    p.energy+p.mass + line b 392 (8*p.m)+line c 448 (8*p.m)+line e 49 p.m+
    line a (2352-p.m) (40*p.m-p.mass) ≤ p.m*(p.m+56) := by
  have w := p.tangent p.pts b
  have x := p.tangent p.front c
  have y := p.tangent p.parents e
  have z := p.tangent p.rest a
  rw [p.pc,p.sizes.1] at w;rw [p.fc,p.sizes.2.1] at x
  rw [p.rc,p.sizes.2.2.1] at y
  rw [p.sizes.2.2.2,show (p.rest.length:Int)=2352-p.m by unfold m;have := p.zc;omega] at z
  have := p.gram
  rw [show ((392:Nat):Int)=392 by decide] at w
  rw [show ((448:Nat):Int)=448 by decide] at x
  rw [show ((49:Nat):Int)=49 by decide] at y
  omega
theorem localCost (t d : Int) (b : 17≤t ∧ t≤d ∧ d≤40) :
    t*(t+d-57)+680 ≤ d*d ∧
    9*(t*(t+d-57))-812 ≤ 19*(d*d)-570*d ∧
    5*(t*(t+d-57))-7308 ≤ 19*(d*d)-798*d := by
  have u := Int.mul_nonneg (show 0≤t-17 by omega) (show 0≤d-t by omega)
  have v := Int.mul_nonneg (show 0≤d-17 by omega) (show 0≤40-d by omega)
  have w := step d 28
  have w0 := step d 17
  have h := step d 19
  have l := step d 18
  have e := step d 23
  by_cases c : 20≤d
  · have x := Int.mul_nonneg (show 0≤d-t by omega) (show 0≤t+2*d-57 by omega)
    simp only [Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_left_comm t 2] at x u v ⊢
    simp only [Int.mul_comm d t,Int.mul_left_comm d 2] at x u
    omega
  · have y := Int.mul_nonneg (show 0≤t-17 by omega) (show 0≤40-d-t by omega)
    simp only [Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add] at y u v ⊢
    omega
theorem prices :
    680*p.m ≤ p.energy ∧ -812*p.m ≤ 19*p.energy-570*p.mass ∧
    -7308*p.m ≤ 19*p.energy-798*p.mass := by
  let f := fun i => p.t i*(p.t i+p.d i-57)
  let g := fun i => p.d i*p.d i
  have a := mono p.u.ls (fun i => f i+680) g (fun i _ => (localCost _ _ (p.bounds i)).1)
  have b := mono p.u.ls (fun i => 9*f i-812) (fun i => 19*g i-570*p.d i)
    (fun i _ => (localCost _ _ (p.bounds i)).2.1)
  have c := mono p.u.ls (fun i => 5*f i-7308) (fun i => 19*g i-798*p.d i)
    (fun i _ => (localCost _ _ (p.bounds i)).2.2)
  simp only [add,sub,scale,constant] at a b c
  have q : 0 ≤ S p.u.ls f := p.surplus
  unfold energy m mass;unfold g at a b c;omega
theorem chord (l x r : Int) (a : l≤x) (b : x≤r) : x*x≤(l+r)*x-l*r := by
  have h := Int.mul_nonneg (show 0≤x-l by omega) (show 0≤r-x by omega)
  simp only [Int.mul_sub,Int.sub_mul] at h;rw [Int.mul_comm x r] at h
  rw [Int.add_mul];omega
theorem support : 1535 ≤ p.m := by
  have h := p.prices
  have pos : 1≤p.m := by unfold m;have := p.nonempty;omega
  have r : 681 ≤ p.m := by
    have e := p.census 0 0 0 0
    simp only [line,Int.mul_zero,Int.zero_add,Int.one_mul,Int.mul_add] at e
    by_cases b : p.m ≤ 680
    · have w := chord 1 p.m 680 pos b;omega
    · omega
  apply Classical.byContradiction;intro no
  by_cases b : p.m≤1300
  · have z := p.census 15 18 16 18
    have := chord 681 p.m 1300 r b
    simp only [line,Int.mul_add,Int.sub_mul,Int.mul_sub] at z
    omega
  · have z := p.census 21 31 27 31
    have := chord 1301 p.m 1534 (by omega) (by omega)
    simp only [line,Int.mul_add,Int.sub_mul,Int.mul_sub] at z
    omega
#print axioms support
variable {I R : Type}
/- An envelope is the table of available group slots in the occupied groups.
   Each entry counts edges from a child to the indicated target group. -/
structure Envelope (p : Pair V W) (I R : Type) where
  r : Universe R
  children : R → List I
  size : ∀ j, (children j).length=48
  a : V → I
  spare : List I
  enumerate : ∀ f : I → Int, S (p.u.ls.map a ++ spare) f =
    S r.ls (fun j => S (children j) f)
  slot : I → R → Int
  other : I → List Int
  otherSize : ∀ i, (other i).length+r.ls.length=49
  otherBit : ∀ i x, x∈other i → x≤1
  row : ∀ i, S r.ls (slot i)+S (other i) id=40
  bounded : ∀ i j, slot i j≤1
  contains : ∀ i, p.d i ≤ S r.ls (slot (a i))
  parentPts : R → List W
  eight : ∀ k, (parentPts k).length=8
  incidence : I → W → Int
  own : ∀ j i, i ∈ children j → slot i j=0
  cover : ∀ j k, j≠k → ∀ w ∈ parentPts k, S (children j) (fun i => incidence i w)=1
  short : ∀ j k, j≠k → ∀ i ∈ children j, slot i k + S (parentPts k) (incidence i)=1
  silent : (r.ls.length:Int)+S p.parents (fun w => if bc p.u p.C w=0 then (1:Int) else 0)=49
namespace Envelope
variable {p : Pair V W} (e : Envelope p I R)
include e in
theorem flow (j k : R) : S (e.children j) (fun i => e.slot i k)=40-40*eqI j k := by
  by_cases q : j=k
  · subst k
    have l : S (e.children j) (fun i => e.slot i j)=S (e.children j) (fun _ => 0) := by
      unfold S;apply congrArg List.sum;exact List.map_congr_left (e.own j)
    rw [l,constant];simp [eqI]
  have l : S (e.children j) (fun i => e.slot i k+S (e.parentPts k) (e.incidence i)) =
      S (e.children j) (fun _ => 1) := by
    unfold S;apply congrArg List.sum;exact List.map_congr_left (e.short j k q)
  have c : S (e.parentPts k) (fun w => S (e.children j) (fun i => e.incidence i w)) =
      S (e.parentPts k) (fun _ => 1) := by
    unfold S;apply congrArg List.sum;exact List.map_congr_left (e.cover j k q)
  rw [add,swap,c,constant,constant,e.eight,e.size] at l
  rw [show eqI j k=0 from if_neg q];omega
include e in
theorem budget (lim : e.r.ls.length ≤ 35) : p.m≤1680 ∧ p.mass≤26*p.m+3920 := by
  have c := e.enumerate (fun _ => 1)
  simp only [constant,List.length_append,List.length_map,e.size,
    Int.natCast_add,Int.mul_one] at c
  let f := fun i => S e.r.ls (e.slot i)
  let r := (e.r.ls.length:Int)
  have s : ∀ j, S (e.children j) f=r*40-40 := by
    intro j;unfold f;rw [swap]
    simp only [e.flow,sub,constant,scale,deltaOne];unfold r;omega
  have h := e.enumerate f
  rw [app] at h
  simp only [s,constant] at h
  have q : S (p.u.ls.map e.a) f=S p.u.ls (fun i => f (e.a i)) := by simp [S,Function.comp_def]
  rw [q] at h
  have l := mono p.u.ls p.d (fun i => f (e.a i)) (fun i _ => e.contains i)
  have t := mono e.spare (fun _ => r-9) f (by
    intro i _
    have b := mono (e.other i) id (fun _ => 1) (fun x hx => e.otherBit i x hx)
    rw [constant] at b;have := e.otherSize i
    have z : f i+S (e.other i) id=40 := e.row i
    change r-9 ≤ f i;unfold r;omega)
  rw [constant] at t
  have lo : 1535 ≤ (p.u.ls.length:Int) := p.support
  have eq : (e.spare.length:Int) = r*48-p.u.ls.length := by unfold r;omega
  rw [eq] at t
  change _ = r*(r*40-40) at h
  rw [Int.mul_comm r 40] at h
  have z := Int.mul_nonneg (show 0≤35-r by unfold r;omega)
    (show 0≤(p.u.ls.length:Int)-8*(r-14) by unfold r;omega)
  have q : r ≤ 35 := by unfold r;omega
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm r 8,
    Int.mul_comm (p.u.ls.length:Int) r,Int.mul_left_comm r 48,Int.mul_left_comm r 40] at t h z
  unfold m mass;omega
include e in
theorem reduced (lim : e.r.ls.length ≤ 35) (x : Int) :
    line x 35 p.m ≤ sq p.u p.C p.parents := by
  have h := mono p.parents (fun w =>
    (2*x+1)*bc p.u p.C w-x*(x+1)+(x*(x+1))*(if bc p.u p.C w=0 then (1:Int) else 0))
    (fun w => bc p.u p.C w*bc p.u p.C w) (by
      intro w _
      by_cases b : bc p.u p.C w=0
      · simp [b];omega
      · simpa only [if_neg b,Int.mul_zero,Int.add_zero] using step (bc p.u p.C w) x)
  rw [add,sub,scale,constant,scale,p.rc,p.sizes.2.2.1] at h
  rw [show ((49:Nat):Int)=49 by decide] at h
  have z := step 0 x
  simp only [Int.mul_zero] at z
  have u := Int.mul_le_mul_of_nonneg_left (show 14≤S p.parents (fun w => if bc p.u p.C w=0 then (1:Int) else 0) by have := e.silent;omega) (show 0≤x*(x+1) by omega)
  rw [Int.mul_comm _ 14] at u
  unfold line sq;omega
include e in
theorem reducedCensus (lim : e.r.ls.length ≤ 35) (a b c l : Int) :
    p.energy+p.mass + line b 392 (8*p.m)+line c 448 (8*p.m)+line l 35 p.m+
    line a (2352-p.m) (40*p.m-p.mass) ≤ p.m*(p.m+56) := by
  have w := p.tangent p.pts b
  have x := p.tangent p.front c
  have y := e.reduced lim l
  have z := p.tangent p.rest a
  rw [p.pc,p.sizes.1] at w;rw [p.fc,p.sizes.2.1] at x
  rw [p.sizes.2.2.2,show (p.rest.length:Int)=2352-p.m by unfold m;have := p.zc;omega] at z
  rw [show ((392:Nat):Int)=392 by decide] at w
  rw [show ((448:Nat):Int)=448 by decide] at x
  have := p.gram
  omega
include e in
theorem strong (lim : e.r.ls.length ≤ 35) : 57*p.mass ≤ 2*p.energy := by
  have top : ∀ i, p.d i≤35 := by
    intro i
    have z := mono e.r.ls (e.slot (e.a i)) (fun _ => 1) (fun j _ => e.bounded _ j)
    rw [constant] at z;have := e.contains i;omega
  have b := mono p.u.ls (fun i => p.t i*(p.t i+p.d i-57))
    (fun i => 2*(p.d i*p.d i)-57*p.d i) (by
      intro i _
      obtain ⟨j,q⟩ := p.exist i
      have := p.price i j q;have := top j;have := p.bounds i
      have h := Int.mul_nonneg (show 0≤p.d i-p.t i by omega)
        (show 0≤p.d i+p.d i+p.t i-57 by omega)
      simp only [Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add] at h ⊢
      rw [Int.mul_comm (p.d i) (p.t i)] at h;omega)
  rw [sub,scale,scale] at b
  have := p.surplus;unfold mass energy;omega
include e in
theorem exclusion : 36 ≤ e.r.ls.length := by
  apply Classical.byContradiction;intro h0
  have lim : e.r.ls.length≤35 := by omega
  obtain ⟨hi,h⟩ := e.budget lim
  have lo := p.support
  have y := e.strong lim
  by_cases b : p.m ≤ 1640
  · have z := e.reducedCensus lim 25 32 28 46
    have := chord 1535 p.m 1640 lo b
    simp only [line,Int.mul_add,Int.sub_mul,Int.mul_sub] at z;omega
  · have z := e.reducedCensus lim 27 33 29 47
    have := chord 1641 p.m 1680 (by omega) hi
    simp only [line,Int.mul_add,Int.sub_mul,Int.mul_sub] at z;omega
end Envelope
#print axioms Envelope.exclusion
theorem changedEntries :
    26095 ≤ S p.u.ls (fun i => S p.u.ls (p.loss i)) ∧
    26095 ≤ S p.u.ls (fun i => S p.u.ls (p.gain i)) := by
  have z := mono p.u.ls (fun _ => 17) p.t (fun i _ => (p.bounds i).1)
  rw [constant] at z
  have b := p.support
  unfold m at b
  simp only [p.gainSum]
  unfold t at z ⊢
  omega
end Pair
#print axioms Pair.changedEntries

/- Common boundary coefficients and the two possible incidence charts.
   The labels P and H may differ. Only their incidence columns change. -/
structure Chart (V W P H : Type) where
  g : Dual V P H
  pc : g.p.ls.length=392
  hc : g.h.ls.length=392
  a : V → V → Int
  b : V → V → Int
  link : V → W → Int
  front : List W
  parents : List W
  rest : List W
  fc : front.length=448
  rc : parents.length=49
  zc : rest.length+g.v.ls.length=2352
  nonempty : 0<g.v.ls.length
  changed : ∀ i, a i≠b i
  bitsA : ∀ i j, a i j=0 ∨ a i j=1
  bitsB : ∀ i j, b i j=0 ∨ b i j=1
  bitsL : ∀ i w, link i w=0 ∨ link i w=1
  bitsP : ∀ i x, g.B i x=0 ∨ g.B i x=1
  bitsH : ∀ i y, g.C i y=0 ∨ g.C i y=1
  sa : ∀ i j, a i j=a j i
  sb : ∀ i j, b i j=b j i
  fa : ∀ i, S front (link i)=8
  ra : ∀ i, S parents (link i)=1
  za : ∀ i, S rest (link i)+S g.v.ls (a i)=40
namespace Chart
variable (q : Chart V W P H)
def agreeOn {U : Type} (D : V → U → Int) :=
  ∀ i, Dual.response q.g.v D (q.a i)=Dual.response q.g.v D (q.b i)
def identityOn {U : Type} (l : List U) (D : V → U → Int) :=
  ∀ i j, S q.g.v.ls (fun k => q.a i k*q.a j k)+q.a i j+
    S l (fun x => D i x*D j x)+S (q.front++q.parents++q.rest) (fun w => q.link i w*q.link j w)
      = 56*eqI i j+1
def point := q.agreeOn q.g.B ∧ q.agreeOn q.link ∧ q.identityOn q.g.p.ls q.g.B
def plane := q.agreeOn q.g.C ∧ q.agreeOn q.link ∧ q.identityOn q.g.h.ls q.g.C
theorem invariant : q.point ↔ q.plane := by
  unfold point plane agreeOn identityOn
  simp only [q.g.unconditional,q.g.gram]
theorem deg (h : q.point) (i : V) : S q.g.v.ls (q.a i)=S q.g.v.ls (q.b i) := by
  have l := congrArg (S q.g.p.ls) (h.1 i)
  rw [Dual.weight _ _ _ q.g.wb,Dual.weight _ _ _ q.g.wb] at l;omega
def merge (i : V) : P ⊕ W → Int
  | .inl x => q.g.B i x
  | .inr y => q.link i y
theorem liftSum {U D : Type} (l : List U) (f : U → D) (c : D → Int) :
    S (l.map f) c=S l (fun i => c (f i)) := by simp [S,Function.comp_def]
def pair (h : q.point) : Pair V (P ⊕ W) where
  u := q.g.v
  nonempty := q.nonempty
  A := q.a
  B := q.b
  C := q.merge
  pts := q.g.p.ls.map Sum.inl
  front := q.front.map Sum.inr
  parents := q.parents.map Sum.inr
  rest := q.rest.map Sum.inr
  pc := by rw [List.length_map,q.pc]
  fc := by rw [List.length_map,q.fc]
  rc := by rw [List.length_map,q.rc]
  zc := by rw [List.length_map,q.zc]
  ab := q.bitsA
  bb := q.bitsB
  cb i w := by cases w with
    | inl x => exact q.bitsP i x
    | inr y => exact q.bitsL i y
  sa := q.sa
  sb := q.sb
  changed := q.changed
  pa i := by rw [liftSum];exact q.g.wb i
  fa i := by rw [liftSum];exact q.fa i
  ra i := by rw [liftSum];exact q.ra i
  za i := by rw [liftSum];exact q.za i
  equal := q.deg h
  mixed i w := by
    cases w with
    | inl x =>
      have e := congrFun (h.1 i) x
      unfold Dual.response at e
      simpa only [merge,Int.mul_comm] using e
    | inr y =>
      have e := congrFun (h.2.1 i) y
      unfold Dual.response at e
      simpa only [merge,Int.mul_comm] using e
  path i j := by
    have t := h.2.2 i j
    simp only [Pair.app,liftSum,merge] at t ⊢
    omega
theorem joint (h : q.point ∨ q.plane) :
    q.point ∧ q.plane ∧ 1535 ≤ q.g.v.ls.length ∧
    (∀ i, 17 ≤ S q.g.v.ls (fun j => q.a i j*(1-q.b i j))) ∧
    (∀ (I R : Type) (e : q.point), ∀ r : (q.pair e).Envelope I R, 36 ≤ r.r.ls.length) := by
  have p := h.elim id q.invariant.mpr
  have s : 1535 ≤ (q.g.v.ls.length:Int) := (q.pair p).support
  exact ⟨p,q.invariant.mp p,by omega,fun i => ((q.pair p).bounds i).1,
    fun _ _ _ r => r.exclusion⟩
#print axioms invariant
#print axioms joint
/- Mixed block of the Moore equation. L is the contribution from the
   fixed part, including the direct edge. It is shared by both fillings. -/
def panel {T : Type} (D : V → T → Int) (L : V → T → Int) (A : V → V → Int) :=
  ∀ i x, S q.g.v.ls (fun j => A i j*D j x)+L i x=1
theorem agreement {T : Type} (D : V → T → Int) (L : V → T → Int)
    (a : q.panel D L q.a) (b : q.panel D L q.b) : q.agreeOn D := by
  intro i;funext x
  have h := a i x;have k := b i x
  have m : S q.g.v.ls (fun j => q.a i j*D j x)=S q.g.v.ls (fun j => q.b i j*D j x) := by omega
  unfold Dual.response;simpa only [Int.mul_comm] using m
def fillings {T : Type} (l : List T) (D : V → T → Int) :=
  q.identityOn l D ∧ (∃ L, q.panel D L q.a ∧ q.panel D L q.b) ∧
    (∃ L, q.panel q.link L q.a ∧ q.panel q.link L q.b)
theorem transfer {T : Type} (l : List T) (D : V → T → Int) (f : q.fillings l D) :
    q.agreeOn D ∧ q.agreeOn q.link ∧ q.identityOn l D := by
  obtain ⟨e,⟨L,h,t⟩,⟨U,x,y⟩⟩ := f
  exact ⟨q.agreement D L h t,q.agreement q.link U x y,e⟩
def valid := q.fillings q.g.p.ls q.g.B ∨ q.fillings q.g.h.ls q.g.C
theorem asPoint (h : q.valid) : q.point := by
  rcases h with a|a
  · exact q.transfer _ _ a
  · exact q.invariant.mpr (q.transfer _ _ a)
variable {I R : Type}
theorem main (h : q.valid) (r : (q.pair (q.asPoint h)).Envelope I R) :
    q.point ∧ q.plane ∧ 1535 ≤ q.g.v.ls.length ∧ 36 ≤ r.r.ls.length ∧
    (∀ i, 17 ≤ S q.g.v.ls (fun j => q.a i j*(1-q.b i j))) ∧
    26095 ≤ S q.g.v.ls (fun i => S q.g.v.ls (fun j => q.a i j*(1-q.b i j))) ∧
    26095 ≤ S q.g.v.ls (fun i => S q.g.v.ls (fun j => q.b i j*(1-q.a i j))) := by
  obtain ⟨x,y,m,t,z⟩ := q.joint (Or.inl (q.asPoint h))
  exact ⟨x,y,m,z I R _ r,t,(q.pair (q.asPoint h)).changedEntries⟩
theorem freeze (h : q.valid) (r : (q.pair (q.asPoint h)).Envelope I R) :
    2352-q.g.v.ls.length ≤ 817 ∧ 49-r.r.ls.length ≤ 13 := by
  obtain ⟨_,_,m,n,_⟩ := q.main h r
  omega
#print axioms main
#print axioms freeze
end Chart
end Comparison
end
end Residue
