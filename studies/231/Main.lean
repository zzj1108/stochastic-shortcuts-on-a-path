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

/- A pair of completions viewed from a common boundary.
   No dimensions or candidate counts are prescribed. -/
structure Duel (V W : Type) where
  u : Universe V
  out : List W
  A : V → V → Int
  B : V → V → Int
  C : V → W → Int
  ab : ∀ i j, A i j=0 ∨ A i j=1
  bb : ∀ i j, B i j=0 ∨ B i j=1
  cb : ∀ i w, C i w=0 ∨ C i w=1
  sa : ∀ i j, A i j=A j i
  sb : ∀ i j, B i j=B j i
  da : ∀ i, A i i=0
  db : ∀ i, B i i=0
  degree : ∀ i, S u.ls (A i) + S out (C i)=57
  equal : ∀ i, S u.ls (A i)=S u.ls (B i)
  mixed : ∀ i w, S u.ls (fun j => A i j*C j w)=S u.ls (fun j => B i j*C j w)
  path : ∀ i j, S u.ls (fun k => A i k*A j k)+A i j+
    S out (fun w => C i w*C j w)=56*eqI i j+1
  pathB : ∀ i j, S u.ls (fun k => B i k*B j k)+B i j+
    S out (fun w => C i w*C j w)=56*eqI i j+1

namespace Duel
variable (p : Duel V W)
def flip : Duel V W where
  u := p.u
  out := p.out
  A := p.B
  B := p.A
  C := p.C
  ab := p.bb
  bb := p.ab
  cb := p.cb
  sa := p.sb
  sb := p.sa
  da := p.db
  db := p.da
  degree i := by rw [← p.equal];exact p.degree i
  equal i := (p.equal i).symm
  mixed i w := (p.mixed i w).symm
  path := p.pathB
  pathB := p.path
def d (i : V) := S p.u.ls (p.A i)
def loss (i j : V) := p.A i j*(1-p.B i j)
def gain (i j : V) := p.B i j*(1-p.A i j)
def t (i : V) := S p.u.ls (p.loss i)
def overlap (i j : V) := S p.out (fun w => p.C i w*p.C j w)
theorem ext (i : V) : S p.out (p.C i)=57-p.d i := by
  unfold d;have := p.degree i;omega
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
theorem exist (i : V) (diff : p.A i≠p.B i) : ∃ j, p.loss i j=1 := by
  apply Classical.byContradiction;intro n
  apply diff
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
  have := p.ab i j;omega
theorem cover (i j : V) (e : p.loss i j=1) : 57-p.d j ≤ S p.u.ls (fun k => p.gain i k*S p.out (fun w => p.C j w*p.C k w)) ∧
    ∀ k, p.gain i k*S p.out (fun w => p.C j w*p.C k w) ≤ p.gain i k := by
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
  refine ⟨r,?_⟩
  intro k

  rcases p.gb i k with a|a
  · simp [a]
  have d : j≠k := by
    intro q;subst k;unfold gain at a;unfold loss at e
    rcases p.ab i j with b|b <;> simp [b] at a e
  simpa only [a,Int.one_mul] using p.simple j k d
theorem revLoss (i j : V) : p.loss i j=p.loss j i := by
  unfold loss;rw [p.sa i j,p.sb i j]
theorem facts (i j : V) (e : p.loss i j=1) : p.A i j=1 ∧ p.B i j=0 ∧ i≠j := by
  have n : i≠j := by intro r;subst j;unfold loss at e;rw [p.da] at e;omega
  unfold loss at e
  rcases p.ab i j with a|a <;> rcases p.bb i j with b|b <;> simp [a,b,n] at e ⊢
theorem price (i j : V) (e : p.loss i j=1) : 57≤p.t i+p.d j := by
  obtain ⟨lo,up⟩ := p.cover i j e
  have z := mono p.u.ls _ _ (fun k _ => up k)
  rw [p.gainSum] at z;omega
theorem spent (i : V) : p.t i ≤ p.d i := by
  apply mono;intro j _;unfold loss
  rcases p.ab i j with a|a <;> rcases p.bb i j with b|b <;> simp [a,b]
theorem flipped (i : V) : p.flip.d i=p.d i ∧ p.flip.t i=p.t i :=
  ⟨(p.equal i).symm,p.gainSum i⟩
theorem cost (i j : V) (e : p.loss i j=1) :
    57≤p.t i+p.d j ∧ 57≤p.t j+p.d i := by
  exact ⟨p.price _ _ e,p.price _ _ (by rwa [p.revLoss])⟩
theorem nonneg (i j : V) : 0≤p.overlap i j := by
  apply nn;intro w _
  rcases p.cb i w with a|a <;> rcases p.cb j w with b|b <;> simp [a,b]
theorem clean (i j : V) (a : p.A i j=1) : p.overlap i j=0 := by
  have n : i≠j := by intro r;subst j;rw [p.da] at a;omega
  have z := p.path i j;rw [show eqI i j=0 from if_neg n] at z
  have := nn p.u.ls (fun k => p.A i k*p.A j k) (by
    intro k _;rcases p.ab i k with u|u <;> rcases p.ab j k with b|b <;> simp [u,b])
  have := p.nonneg i j;unfold overlap at *;omega
theorem noTriangle (i j k : V) (a : p.A i j=1) (b : p.A i k=1) : p.A j k=0 := by
  have n : i≠j := by intro r;subst j;rw [p.da] at a;omega
  have z := p.path i j;rw [show eqI i j=0 from if_neg n] at z
  have q := term p.u.ls (fun x => p.A i x*p.A j x) (by
    intro x _;rcases p.ab i x with u|u <;> rcases p.ab j x with v|v <;> simp [u,v]) k (p.u.all k)
  dsimp only at q;rw [b] at q;have := p.nonneg i j;unfold overlap at *
  have := p.ab j k;omega
theorem witness (i j : V) (e : p.loss i j=1) : ∃ k, p.B i k=1 ∧ p.B j k=1 := by
  obtain ⟨a,b,n⟩ := p.facts i j e
  have z := p.pathB i j;rw [show eqI i j=0 from if_neg n] at z
  have l := p.clean i j a;unfold overlap at l
  obtain ⟨k,w⟩ := pick p.u (fun k => p.B i k*p.B j k) (by
    intro k;rcases p.bb i k with u|u <;> rcases p.bb j k with v|v <;> simp [u,v]) (by omega)
  exact ⟨k,by rcases p.bb i k with u|u <;> rcases p.bb j k with v|v <;> simp [u,v] at w ⊢⟩
/- Count gains disjoint from a specified deleted neighbour's boundary row. -/
def hole (i j k : V) := p.gain i k-p.gain i k*p.overlap j k
theorem holes (i j : V) (e : p.loss i j=1) :
    (∀ k, 0≤p.hole i j k) ∧ S p.u.ls (p.hole i j) ≤ p.t i+p.d j-57 := by
  obtain ⟨lo,up⟩ := p.cover i j e
  constructor
  · intro k;have := up k;unfold hole overlap;omega
  · unfold hole overlap;rw [sub,p.gainSum];omega
theorem needs (i j k : V) (e : p.loss i j=1) (x : p.B i k=1) (y : p.B j k=1)
    (a : p.A i k=0) : 58 ≤ p.t i+p.d j := by
  have z := p.holes i j e
  have q := term p.u.ls (p.hole i j) (fun k _ => z.1 k) k (p.u.all k)
  have w : p.overlap j k=0 := p.flip.clean j k y
  have r : p.hole i j k=1 := by simp [hole,gain,x,a,w]
  rw [r] at q;omega
theorem strict (i j : V) (e : p.loss i j=1) :
    58≤p.t i+p.d j ∨ 58≤p.t j+p.d i := by
  obtain ⟨k,x,y⟩ := p.witness i j e
  rcases p.ab i k with a|a
  · exact Or.inl (p.needs i j k e x y a)
  · exact Or.inr (p.needs j i k (by rwa [p.revLoss]) y x (p.noTriangle i j k (p.facts i j e).1 a))
theorem allGone (i : V) (e : p.t i=p.d i) (k : V) (x : p.A i k=1) : p.B i k=0 := by
  have z := extSum p.u (p.loss i) (p.A i) (by
    intro j;unfold loss
    rcases p.ab i j with a|a <;> rcases p.bb i j with b|b <;> simp [a,b]) e
  exact (p.facts i k (by rw [z];exact x)).2.1
theorem allNew (i : V) (e : p.t i=p.d i) (k : V) (x : p.B i k=1) : p.A i k=0 :=
  p.flip.allGone i (by rw [(p.flipped i).1,(p.flipped i).2,e]) k x
theorem highPair (i j : V) (e : p.loss i j=1) (a : p.t i=p.d i) (b : p.t j=p.d j) :
    ∃ k, p.gain i k=1 ∧ 59≤p.t i+p.d k := by
  obtain ⟨k,x,y⟩ := p.witness i j e
  have xi := p.allNew i a k x
  have yj := p.allNew j b k y
  have g : p.flip.loss i k=1 := by change p.gain i k=1;simp [gain,x,xi]
  obtain ⟨l,u,v⟩ := p.flip.witness i k g
  change p.A i l=1 at u
  change p.A k l=1 at v
  have n : j≠l := by intro r;subst l;rw [p.sa] at v;omega
  have one : ∀ w, p.A i w=1 → p.overlap k w=0 → p.flip.hole i k w=1 := by
    intro w h z
    change p.loss i w - p.loss i w*p.overlap k w=1
    simp [z,loss,h,p.allGone i a w h]
  have F := p.flip.holes i k g
  have t := atLeastTwo p.u _ F.1 j l n
    (one j (p.facts i j e).1 (p.flip.clean k j (by change p.B k j=1;rw [p.sb];exact y)))
    (one l u (p.clean k l v))
  change 2≤S p.flip.u.ls (p.flip.hole i k) at t
  have z := F.2;rw [(p.flipped i).2,(p.flipped k).1] at z
  exact ⟨k,g,by omega⟩

def Sparse := ∀ i j, p.A i j≠p.B i j → p.d i+p.d j≤58
theorem threshold (s : p.Sparse) (i j : V) (e : p.loss i j=1) :
    p.d i+p.d j=58 ∧
    ((p.t i=p.d i ∧ p.t j=p.d j-1) ∨ (p.t j=p.d j ∧ p.t i=p.d i-1)) := by
  obtain ⟨a,b,_⟩ := p.facts i j e
  have r := s i j (by omega)
  have := p.strict i j e;have := p.cost i j e;have := p.spent i;have := p.spent j
  have l : ¬(p.t i=p.d i ∧ p.t j=p.d j) := by
    intro q
    obtain ⟨k,g,u⟩ := p.highPair i j e q.1 q.2
    have y := p.flip.facts i k g
    change p.B i k=1 ∧ p.A i k=0 ∧ i≠k at y
    have := s i k (by omega);omega
  omega
def ActiveAll := ∀ i, p.A i≠p.B i
def low (i : V) : Int := p.d i-p.t i
theorem status (s : p.Sparse) (c : p.ActiveAll) (i : V) :
    p.low i=0 ∨ p.low i=1 := by
  obtain ⟨j,e⟩ := p.exist i (c i)
  have := p.threshold s i j e;unfold low;omega
theorem exactDegree (s : p.Sparse) (c : p.ActiveAll) (cap : ∀ i, p.d i≤29)
    (i : V) : p.d i=29 := by
  obtain ⟨j,e⟩ := p.exist i (c i)
  have := p.threshold s i j e;have := cap j;have := cap i;omega
theorem edgeValue (s : p.Sparse) (c : p.ActiveAll) (i j : V) (e : p.A i j=1) :
    p.loss i j+p.A i j*p.low j=p.A i j+p.loss i j*(1-p.low i) := by
  by_cases b : p.B i j=1
  · have l : p.low j=1 := by
      have v := p.status s c j
      have n : p.low j≠0 := by
        intro h;unfold low at h
        have := p.allGone j (by omega) i (by rw [p.sa];exact e)
        rw [p.sb] at this;omega
      omega
    simp [loss,b,l]
  · have f : p.loss i j=1 := by simp [loss,e,(p.bb i j).resolve_right b]
    have := p.threshold s i j f
    rw [f,e];unfold low;omega
def applyA (x : V → Int) (i : V) := S p.u.ls (fun j => p.A i j*x j)
theorem lowRow (s : p.Sparse) (c : p.ActiveAll) (i : V) :
    p.applyA p.low i=p.d i-p.t i*p.low i := by
  have e : (fun j => p.loss i j+p.A i j*p.low j)=
      (fun j => p.A i j+p.loss i j*(1-p.low i)) := by
    funext j;rcases p.ab i j with a|a
    · simp [loss,a]
    · exact p.edgeValue s c i j a
  have y := congrArg (S p.u.ls) e
  rw [add,add,right,Int.mul_sub,Int.mul_one] at y
  unfold applyA d t;omega
def vec (i : V) := 29-57*p.low i
theorem eig (s : p.Sparse) (c : p.ActiveAll) (cap : ∀ i, p.d i≤29) (i : V) :
    p.applyA p.vec i= -28*p.vec i := by
  have eq : p.applyA p.vec i=29*p.d i-57*p.applyA p.low i := by
    simp only [applyA,vec,Int.mul_sub,Int.mul_left_comm (p.A i _) 57,sub,scale,right,d,
      Int.mul_comm 29]
  rw [eq,p.lowRow s c];unfold vec
  have z := p.exactDegree s c cap i
  have d : p.low i=p.d i-p.t i := rfl
  rcases p.status s c i with a|a <;> rw [a] <;> omega
/- All norms below are squared.  No spectral library or floating point bounds. -/
def dot (x y : V → Int) := S p.u.ls (fun i => x i*y i)
def norm (x : V → Int) := p.dot x x
theorem square (x : Int) : 0≤x*x := by
  by_cases e : 0≤x
  · exact Int.mul_nonneg e e
  have z := Int.mul_nonneg (show 0≤ -x by omega) (show 0≤ -x by omega)
  simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using z
theorem adjoint (x y : V → Int) : p.dot x (p.applyA y)=p.dot (p.applyA x) y := by
  unfold dot applyA;simp only [← scale,← right]
  rw [swap];congr 1;funext i;congr 1;funext j
  rw [p.sa j i,← Int.mul_assoc,Int.mul_comm (x j)]
def ct (x : V → Int) (w : W) := S p.u.ls (fun i => p.C i w*x i)
theorem contract (x : V → Int) (i : V) :
    p.applyA (p.applyA x) i+p.applyA x i+S p.out (fun w => p.C i w*p.ct x w)
    =56*x i+S p.u.ls x := by
  have z := congrArg (S p.u.ls) (funext fun j => congrArg (fun b : Int => b*x j) (p.path i j))
  dsimp only at z
  simp only [Int.add_mul,add,Int.one_mul,← right,Int.mul_assoc,scale,delta] at z
  rw [swap p.u.ls p.u.ls (fun j k => p.A i k*(p.A j k*x j)),
      swap p.u.ls p.out (fun j w => p.C i w*(p.C j w*x j))] at z
  have e : ∀ k, S p.u.ls (fun j => p.A j k*x j)=p.applyA x k := by
    intro k;unfold applyA;congr 1;funext j;rw [p.sa j k]
  simp only [scale,e] at z
  exact z
theorem quadratic (x : V → Int) (z : S p.u.ls x=0) :
    p.norm (p.applyA x)+p.dot x (p.applyA x)≤56*p.norm x := by
  have t := congrArg (S p.u.ls) (funext fun i => congrArg (fun b : Int => x i*b) (p.contract x i))
  dsimp only at t
  simp only [z,Int.add_zero,Int.mul_add,add,Int.mul_left_comm (x _) 56,scale] at t
  have r : S p.u.ls (fun i => x i*S p.out (fun w => p.C i w*p.ct x w))=
      S p.out (fun w => p.ct x w*p.ct x w) := by
    simp only [← scale];rw [swap]
    have e : ∀ i w, x i*(p.C i w*p.ct x w)=p.ct x w*(p.C i w*x i) := by
      intro i w;rw [Int.mul_left_comm,Int.mul_comm (x i),Int.mul_left_comm]
    simp only [e,scale];rfl
  rw [r] at t
  change p.dot x (p.applyA (p.applyA x))+p.dot x (p.applyA x)+_=56*p.norm x at t
  rw [p.adjoint] at t
  have := nn p.out (fun w => p.ct x w*p.ct x w) (fun _ _ => square _)
  unfold norm at t ⊢;omega
theorem sqShift (x y : V → Int) (a : Int) :
    0≤p.norm x+2*a*p.dot y x+a*a*p.norm y := by
  have r : ∀ b c : Int, 0≤b*b+2*a*(c*b)+a*a*(c*c) := by
    intro b c
    have t := square (b+a*c)
    simp only [Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_left_comm b a,Int.mul_left_comm c a,
      Int.mul_comm b c] at t ⊢;omega
  have z := nn p.u.ls (fun i => x i*x i+2*a*(y i*x i)+a*a*(y i*y i))
    (fun i _ => r _ _)
  simp only [add,scale] at z;exact z
theorem spectral (x : V → Int) (z : S p.u.ls x=0) : p.norm (p.applyA x)≤64*p.norm x := by
  have := p.quadratic x z;have := p.sqShift (p.applyA x) x 8;omega
#print axioms spectral
/- The deletion graph is bipartite at the critical endpoint sum.
   Weight each side by its deletion degrees to remove the constant mode. -/
def mass := S p.u.ls p.t
def sign (i : V) := 1-2*p.low i
def wave (i : V) := p.t i*p.sign i
theorem paired (x : V → Int) (b : Int) (r : ∀ i j, p.loss i j=1 → x i+x j=b) :
    2*S p.u.ls (fun i => p.t i*x i)=b*p.mass := by
  have z : ∀ i j, p.loss i j*x i+p.loss j i*x j=b*p.loss i j := by
    intro i j;rw [p.revLoss j i]
    rcases p.lb i j with l|l
    · simp [l]
    · simpa [l] using r i j l
  have h := congrArg (S p.u.ls) (funext fun i =>
    congrArg (S p.u.ls) (funext fun j => z i j))
  simp only [add,right,scale] at h
  rw [swap p.u.ls p.u.ls (fun i j => p.loss j i*x j)] at h
  simp only [right] at h;unfold mass t;omega
theorem moments (s : p.Sparse) (c : p.ActiveAll) :
    S p.u.ls p.wave=0 ∧ 2*p.norm p.wave=57*p.mass ∧
      p.norm p.sign=p.u.ls.length ∧ 2*S p.u.ls (fun i => p.t i*p.low i)=p.mass := by
  have a := p.paired p.sign 0 (by
    intro i j e;have := p.threshold s i j e;unfold sign low;omega)
  have b := p.paired p.t 57 (by intro i j e;have := p.threshold s i j e;omega)
  have d := p.paired p.low 1 (by intro i j e;have := p.threshold s i j e;unfold low;omega)
  have q : ∀ i, p.wave i*p.wave i=p.t i*p.t i := by
    intro i;unfold wave sign;rcases p.status s c i with w|w <;> rw [w] <;> simp [Int.mul_neg,Int.neg_mul]
  have g : ∀ i, p.sign i*p.sign i=1 := by
    intro i;unfold sign;rcases p.status s c i with w|w <;> rw [w] <;> decide
  refine ⟨by unfold wave;omega,?_,?_,by omega⟩
  · simp only [norm,dot,q];exact b
  · simp only [norm,dot,g,constant,Int.mul_one]
theorem signAction (s : p.Sparse) (c : p.ActiveAll) (i : V) :
    p.applyA p.sign i=(p.low i-p.t i)*p.sign i := by
  have z : p.applyA p.sign i=p.d i-2*p.applyA p.low i := by
    simp only [applyA,sign,Int.mul_sub,Int.mul_one,Int.mul_left_comm (p.A i _) 2,sub,scale,d]
  rw [z,p.lowRow s c];unfold sign
  have h : p.low i=p.d i-p.t i := rfl
  rcases p.status s c i with l|l <;> rw [l] <;> omega
theorem cross (s : p.Sparse) (c : p.ActiveAll) :
    p.dot p.sign (p.applyA p.wave)= -28*p.mass := by
  rw [p.adjoint]
  have r : ∀ i, p.applyA p.sign i*p.wave i=p.t i*p.low i-p.t i*p.t i := by
    intro i;rw [p.signAction s c];unfold sign wave sign
    rcases p.status s c i with e|e <;> rw [e] <;>
      simp [Int.mul_neg,Int.neg_mul,Int.sub_mul]
  have q := p.paired p.t 57 (by intro i j e;have := p.threshold s i j e;omega)
  have h := (p.moments s c).2.2.2
  unfold dot;simp only [r,sub];omega
theorem bottleneck (s : p.Sparse) (c : p.ActiveAll) :
    1760*p.mass≤4096*(p.u.ls.length:Int) := by
  obtain ⟨z,w,n,_⟩ := p.moments s c
  have l := p.spectral p.wave z
  have r := p.sqShift (p.applyA p.wave) p.sign 64
  rw [p.cross s c,n] at r;omega
#print axioms bottleneck
/- Rigidity at endpoint sum 58. Only the one-deletion case can escape. -/
theorem positive (c : p.ActiveAll) (i : V) : 1≤p.t i := by
  obtain ⟨j,e⟩ := p.exist i (c i)
  have t := term p.u.ls (p.loss i) (by intro k _;have := p.lb i k;omega) j (p.u.all j)
  unfold Duel.t;omega
theorem twinLeaf (s : p.Sparse) (c : p.ActiveAll) (n : 0<p.u.ls.length) :
    ∃ i, p.t i=1 := by
  apply Classical.byContradiction;intro no
  have l : ∀ i, 2≤p.t i := by
    intro i;have := p.positive c i;have h : p.t i≠1 := fun e => no ⟨i,e⟩;omega
  have u : ∀ i, p.t i≤55 := by
    intro i;obtain ⟨j,e⟩ := p.exist i (c i)
    have := p.threshold s i j e;have := l j;omega
  have z := mono p.u.ls (fun i => p.t i*p.t i+110) (fun i => 57*p.t i) (by
    intro i _;dsimp only
    have a := Int.mul_nonneg (show 0≤p.t i-2 by have := l i;omega)
      (show 0≤55-p.t i by have := u i;omega)
    simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm (p.t i) 55] at a;omega)
  rw [add,constant,scale] at z
  have b := p.paired p.t 57 (by intro i j e;have := p.threshold s i j e;omega)
  have r := p.bottleneck s c
  unfold mass at b r;omega
theorem reverseSparse (s : p.Sparse) : p.flip.Sparse := by
  intro i j e;rw [(p.flipped i).1,(p.flipped j).1];exact s i j (Ne.symm e)
theorem reverseAll (c : p.ActiveAll) : p.flip.ActiveAll := fun i => Ne.symm (c i)
theorem sum57 (s : p.Sparse) (i j : V) (e : p.loss i j=1) : p.t i+p.t j=57 := by
  have := p.threshold s i j e;omega
theorem sumGain (s : p.Sparse) (i j : V) (e : p.gain i j=1) : p.t i+p.t j=57 := by
  have t := p.flip.sum57 (p.reverseSparse s) i j e
  rwa [(p.flipped i).2,(p.flipped j).2] at t
theorem lose (i j : V) (x : p.A i j=1) (y : p.B i j=0) : p.loss i j=1 := by simp [loss,x,y]
theorem gained (i j : V) (x : p.A i j=0) (y : p.B i j=1) : p.gain i j=1 := by simp [gain,x,y]
theorem retainedLow (s : p.Sparse) (c : p.ActiveAll) (i j : V)
    (x : p.A i j=1) (y : p.B i j=1) : p.t i=p.d i-1 := by
  have l := p.status s c i;unfold low at l
  have e : p.t i≠p.d i := by intro h;have := p.allGone i h j x;omega
  omega
theorem onlyKept (i : V) (l : p.t i=p.d i-1) (j k : V)
    (a : p.A i j=1) (b : p.B i j=1) (x : p.A i k=1) (y : p.B i k=1) : j=k := by
  apply Classical.byContradiction;intro n
  have h := atLeastTwo p.u (fun z => p.A i z-p.loss i z) (by
    intro z;unfold loss;rcases p.ab i z with u|u <;> rcases p.bb i z with v|v <;> simp [u,v])
    j k n (by simp [loss,a,b]) (by simp [loss,x,y])
  rw [sub] at h;unfold d t at l;omega
theorem mateChange (s : p.Sparse) (c : p.ActiveAll) (i j k : V)
    (a : p.A i j=1) (b : p.B i j=1) (e : p.loss i k=1) : p.gain j k=1 := by
  have l := p.retainedLow s c i j a b
  obtain ⟨w,x,y⟩ := p.witness i k e
  have h : p.t k=p.d k := by have := p.threshold s i k e;omega
  have r := p.allNew k h w y
  have z : p.A i w=1 := by
    rcases p.ab i w with o|o
    · have := p.needs i k w e x y o
      have f := p.facts i k e;have := s i k (by omega);omega
    · exact o
  have := p.onlyKept i l j w a b z x;subst w
  exact p.gained j k (by rw [p.sa];exact r) (by rw [p.sb];exact y)
theorem mateCount (s : p.Sparse) (c : p.ActiveAll) (i j : V)
    (a : p.A i j=1) (b : p.B i j=1) : p.t i=p.t j := by
  obtain ⟨k,e⟩ := p.exist i (c i)
  have := p.sum57 s i k e
  have := p.sumGain s j k (p.mateChange s c i j k a b e)
  omega
theorem mateSwap (s : p.Sparse) (c : p.ActiveAll) (i j k : V)
    (a : p.A i j=1) (b : p.B i j=1) (n : k≠j) (r : p.A i k=1) : p.B j k=1 := by
  have u := p.retainedLow s c i j a b
  have o := (p.bb i k).resolve_right (fun y => n (p.onlyKept i u k j r y a b))
  have z := p.mateChange s c i j k a b (p.lose i k r o)
  exact (p.flip.facts j k z).1
theorem uniqueLoss (i j k : V) (t : p.t i=1) (a : p.loss i j=1)
    (b : p.loss i k=1) : j=k := by
  apply Classical.byContradiction;intro n
  have z := atLeastTwo p.u (p.loss i) (fun v => by have := p.lb i v;omega) j k n a b
  unfold Duel.t at t;omega
theorem twins (s : p.Sparse) (c : p.ActiveAll) (n : 0<p.u.ls.length) :
    ∃ x y, x≠y ∧ p.t x=56 ∧ p.t y=56 ∧ p.C x=p.C y := by
  obtain ⟨i,l⟩ := p.twinLeaf s c n
  obtain ⟨x,a⟩ := p.exist i (c i)
  obtain ⟨y,b⟩ := p.flip.exist i (p.reverseAll c i)
  have u := p.sum57 s i x a
  have v := p.sumGain s i y b
  have ne : x≠y := by
    intro e;subst y;have := (p.facts i x a).2.1
    have h : p.B i x=1 := (p.flip.facts i x b).1;omega
  refine ⟨x,y,ne,by omega,by omega,?_⟩
  have sing : ∀ (q : Duel V W) (j : V), q.u=p.u → q.t i=1 → q.loss i j=1 →
      q.loss i=eqI j := by
    intro q j _ t e;funext k
    by_cases d : j=k
    · subst k;simp [eqI,e]
    · simp [eqI,d,(q.lb i k).resolve_right (fun r => d (q.uniqueLoss i j k t e r))]
  have z := sing p x rfl l a
  have r : p.gain i=eqI y := sing p.flip y rfl ((p.flipped i).2.trans l) b
  funext w
  have m := p.bal i (fun k => p.C k w) (p.mixed i w)
  rw [z,r,delta,delta] at m;exact m
theorem twinDegree (s : p.Sparse) (c : p.ActiveAll) (i : V) (t : p.t i=56) :
    p.d i=56 ∨ p.d i=57 := by
  have h := p.status s c i;unfold low at h;omega
theorem twinLight (s : p.Sparse) (c : p.ActiveAll) (i : V) (t : p.t i=56) :
    S p.out (p.C i)≤1 := by
  rw [p.ext];have := p.twinDegree s c i t;omega
#print axioms twins
theorem common (i j : V) (n : i≠j) (a : p.A i j=0) (z : p.overlap i j=0) :
    ∃ k, p.A i k=1 ∧ p.A j k=1 := by
  have r := p.path i j;rw [show eqI i j=0 from if_neg n] at r;unfold overlap at z
  obtain ⟨k,w⟩ := pick p.u (fun k => p.A i k*p.A j k) (by
    intro k;rcases p.ab i k with u|u <;> rcases p.ab j k with v|v <;> simp [u,v]) (by omega)
  exact ⟨k,by rcases p.ab i k with u|u <;> rcases p.ab j k with v|v <;> simp [u,v] at w ⊢⟩
theorem absent (s : p.Sparse) (c : p.ActiveAll) (x i : V) (t : p.t x=56)
    (n : x≠i) (a : p.A x i=0) (b : p.B x i=0) : 1≤p.overlap x i := by
  have z := p.nonneg x i
  by_cases o : p.overlap x i=0
  · obtain ⟨k,u,v⟩ := p.common x i n a o
    have d : p.A k i=1 := (p.sa k i).trans v
    rcases p.bb x k with r|r
    · have l := p.lose x k u r
      have h : p.t k=1 := by have := p.sum57 s x k l;omega
      have e : p.B k i=1 := by
        rcases p.bb k i with w|w
        · exact False.elim (n (p.uniqueLoss k x i h (by rwa [p.revLoss]) (p.lose k i d w)))
        · exact w
      have := p.mateSwap s c k i x d e n ((p.sa k x).trans u)
      rw [p.sb i x] at this;omega
    · have := p.mateSwap s c k x i ((p.sa k x).trans u) ((p.sb k x).trans r) (Ne.symm n) d
      omega
  · omega
structure Hubs (x y : V) : Prop where
  ne : x≠y
  left : p.t x=56
  right : p.t y=56
  same : p.C x=p.C y
variable {p} {x y : V}
theorem Hubs.rev (h : p.Hubs x y) : p.Hubs y x :=
  ⟨Ne.symm h.ne,h.right,h.left,h.same.symm⟩
theorem Hubs.back (h : p.Hubs x y) : p.flip.Hubs x y :=
  ⟨h.ne,(p.flipped x).2.trans h.left,(p.flipped y).2.trans h.right,h.same⟩
theorem Hubs.edge (h : p.Hubs x y) (s : p.Sparse) : p.A x y=p.B x y := by
  rcases p.ab x y with a|a <;> rcases p.bb x y with b|b
  · omega
  · have := p.sumGain s x y (p.gained x y a b);have := h.left;have := h.right;omega
  · have := p.sum57 s x y (p.lose x y a b);have := h.left;have := h.right;omega
  · omega
theorem Hubs.disjoint (h : p.Hubs x y) (s : p.Sparse) (c : p.ActiveAll)
    (i : V) (a : p.A x i=1) : p.A y i=0 := by
  rcases p.ab x y with u|u
  · have z := p.absent s c x y h.left h.ne u ((h.edge s).symm.trans u)
    have w := term p.u.ls (fun k => p.A x k*p.A y k) (by
      intro k _;rcases p.ab x k with b|b <;> rcases p.ab y k with d|d <;> simp [b,d]) i (p.u.all i)
    dsimp only at w;rw [a] at w
    have l := p.path x y;rw [show eqI x y=0 from if_neg h.ne] at l
    unfold overlap at z;have := p.ab y i;omega
  · exact p.noTriangle x y i u a
theorem Hubs.move (h : p.Hubs x y) (s : p.Sparse) (c : p.ActiveAll)
    (i : V) (n : y≠i) (a : p.A x i=1) : p.B y i=1 := by
  have z := p.clean x i a
  unfold overlap at z;rw [h.same] at z
  rcases p.bb y i with b|b
  · have t := p.absent s c y i h.right n (h.disjoint s c i a) b
    unfold overlap at t;omega
  · exact b
theorem Hubs.row (h : p.Hubs x y) (s : p.Sparse) (c : p.ActiveAll)
    (i : V) (n : x≠i) (m : y≠i) : p.A x i=p.B y i := by
  rcases p.ab x i with a|a
  · have t : p.B y i=1 → p.A x i=1 :=
      h.rev.back.move (p.reverseSparse s) (p.reverseAll c) i n
    have := p.bb y i;omega
  · exact a.trans (h.move s c i m a).symm
theorem Hubs.avoid (h : p.Hubs x y) (s : p.Sparse) (c : p.ActiveAll)
    (i j : V) (u : x≠i) (v : y≠i) (l : x≠j) (r : y≠j) (e : p.loss i j=1) :
    1≤p.overlap x i := by
  have a : p.A x i=0 := by
    rcases p.ab x i with a|a
    · exact a
    · have w : p.B x i=0 := h.back.rev.disjoint (p.reverseSparse s) (p.reverseAll c) i (h.move s c i v a)
      have b := p.lose x i a w
      have f := p.sum57 s x i b;have := h.left
      exact False.elim (l (p.uniqueLoss i x j (by omega) (by rwa [p.revLoss]) e))
  have b : p.B x i=0 := by
    rcases p.bb x i with b|b
    · exact b
    · have w : p.A y i=1 := (h.rev.row s c i v u).trans b
      have d := p.lose y i w (by rw [← h.row s c i u v];exact a)
      have f := p.sum57 s y i d;have := h.right
      exact False.elim (r (p.uniqueLoss i y j (by omega) (by rwa [p.revLoss]) e))
  exact p.absent s c x i h.left u a b
theorem Hubs.noOther (h : p.Hubs x y) (s : p.Sparse) (c : p.ActiveAll)
    (i j : V) (u : x≠i) (v : y≠i) (l : x≠j) (r : y≠j) : p.loss i j≠1 := by
  intro e
  have a := h.avoid s c i j u v l r e
  have b := h.avoid s c j i l r u v (by rwa [p.revLoss])
  have d := p.clean i j (p.facts i j e).1
  have z := mono p.out (fun w => p.C x w*p.C i w+p.C x w*p.C j w)
    (fun w => p.C x w+p.C i w*p.C j w) (by
      intro w _
      rcases p.cb x w with m|m <;> rcases p.cb i w with n|n <;>
        rcases p.cb j w with t|t <;> simp [m,n,t])
  rw [add,add] at z;have := p.twinLight s c x h.left
  unfold overlap at a b d;omega
theorem Hubs.outside (h : p.Hubs x y) (s : p.Sparse) (c : p.ActiveAll)
    (i j : V) (u : x≠i) (v : y≠i) (l : x≠j) (r : y≠j) : p.A i j=p.B i j := by
  have z := h.noOther s c i j u v l r
  have w : p.gain i j≠1 := h.back.noOther (p.reverseSparse s) (p.reverseAll c) i j u v l r
  unfold loss at z;unfold gain at w
  rcases p.ab i j with a|a <;> rcases p.bb i j with b|b <;> simp [a,b] at z w ⊢
def exchange (x y i : V) := if x=i then y else if y=i then x else i
theorem Hubs.conjugate (h : p.Hubs x y) (s : p.Sparse) (c : p.ActiveAll)
    (i j : V) : p.A i j=p.B (exchange x y i) (exchange x y j) := by
  have a := h.ne
  by_cases u : x=i
  · subst i
    by_cases l : x=j
    · subst j;simp [exchange,p.da,p.db]
    by_cases r : y=j
    · subst j;simp [exchange,a,h.edge s,p.sb y x]
    simpa [exchange,l,r] using h.row s c j l r
  by_cases v : y=i
  · subst i
    by_cases l : x=j
    · subst j;simp [exchange,a,p.sa y x,h.edge s]
    by_cases r : y=j
    · subst j;simp [exchange,a,p.da,p.db]
    simpa [exchange,u,l,r] using h.rev.row s c j r l
  by_cases l : x=j
  · subst j;rw [p.sa,p.sb];simpa [exchange,u,v] using h.row s c i u v
  by_cases r : y=j
  · subst j;rw [p.sa,p.sb];simpa [exchange,u,v,a] using h.rev.row s c i v u
  simpa [exchange,u,v,l,r] using h.outside s c i j u v l r
theorem dichotomy (p : Duel V W) (s : p.Sparse) (c : p.ActiveAll) (n : 0<p.u.ls.length) :
    ∃ x y, p.Hubs x y ∧ ∀ i j, p.A i j=p.B (exchange x y i) (exchange x y j) := by
  obtain ⟨x,y,r,a,b,t⟩ := p.twins s c n
  have h : p.Hubs x y := ⟨r,a,b,t⟩
  exact ⟨x,y,h,h.conjugate s c⟩
#print axioms dichotomy
theorem Hubs.size (h : p.Hubs x y) (s : p.Sparse) (c : p.ActiveAll) :
    p.u.ls.length=114 := by
  have e : (fun i => p.loss x i+p.gain x i+eqI x i+eqI y i)=(fun _ => (1:Int)) := by
    funext i
    by_cases a : x=i
    · subst i;simp [loss,gain,p.da,p.db,eqI,h.ne.symm]
    by_cases b : y=i
    · subst i;rcases p.bb x y with z|z <;> simp [loss,gain,h.edge s,z,eqI,h.ne]
    have q := h.rev.row s c i b a
    have r := h.row s c i a b
    have w : p.A x i≠p.B x i := by
      intro u;apply c i;funext j
      by_cases l : x=j
      · subst j;rw [p.sa,p.sb,u]
      by_cases k : y=j
      · subst j;rw [p.sa,p.sb,q,← u,r]
      exact h.outside s c i j a b l k
    unfold loss gain
    rw [show eqI x i=0 from if_neg a,show eqI y i=0 from if_neg b]
    have := p.ab x i;have := p.bb x i
    rcases p.ab x i with t|t <;> rcases p.bb x i with v|v <;> simp [t,v] at w ⊢
  have z := congrArg (S p.u.ls) e
  rw [add,add,add,p.gainSum,deltaOne,deltaOne,constant] at z
  change p.t x+p.t x+1+1=_ at z
  have := h.left;omega
variable (p)
theorem app {X : Type} (l r : List X) (z : X → Int) :
    S (l++r) z=S l z+S r z := by
  induction l with
  | nil => simp [S]
  | cons i l h => change z i + S (l++r) z=z i + S l z+S r z;rw [h,Int.add_assoc]
def testRow (i : V) : Bool := decide (p.A i≠p.B i)
abbrev Active := {i // p.testRow i=true}
def fixedRows := p.u.ls.filter (fun i => !p.testRow i)
def movers : Universe (p.Active) where
  ls := (p.u.ls.filter (p.testRow)).attachWith (fun i => p.testRow i=true)
    (fun _ h => (List.mem_filter.mp h).2)
  all i := by rw [List.mem_attachWith];exact List.mem_filter.mpr ⟨p.u.all _,i.property⟩
  distinct := by
    apply List.Pairwise.of_map (S:=fun i j : V => i≠j) Subtype.val
      (fun _ _ h e => h (congrArg Subtype.val e))
    simp
    exact List.Pairwise.filter _ p.u.distinct
theorem liftS {X Y : Type} (l : List X) (p : X → Y) (z : Y → Int) :
    S (l.map p) z=S l (fun i => z (p i)) := by simp [S,Function.comp_def]
theorem separate (z : V → Int) :
    S (p.movers).ls (fun i => z i.val)+S (p.fixedRows) z=S p.u.ls z := by
  rw [← liftS _ Subtype.val z]
  unfold movers fixedRows;dsimp only
  have eq : ∀ l : List V, S (l.filter (p.testRow)) z+
      S (l.filter (fun i => !p.testRow i)) z=S l z := by
    intro l;induction l with
    | nil => simp [S]
    | cons i l ih =>
      cases e : p.testRow i <;> simp [e,S] at ih ⊢ <;> omega
  simpa using eq p.u.ls
theorem fixed (k : V) (m : k ∈ p.fixedRows) : p.A k=p.B k := by
  simpa [fixedRows,testRow] using (List.mem_filter.mp m).2
theorem pointwise (i k : V) (m : k ∈ p.fixedRows) : p.A i k=p.B i k := by
  rw [p.sa i k,p.sb i k,p.fixed k m]
theorem cancelFixed (i : V) (z : V → Int)
    (e : S p.u.ls (fun k => p.A i k*z k)=S p.u.ls (fun k => p.B i k*z k)) :
    S (p.movers).ls (fun k => p.A i k.val*z k.val)=
    S (p.movers).ls (fun k => p.B i k.val*z k.val) := by
  have c := mono (p.fixedRows) (fun k => p.A i k*z k) (fun k => p.B i k*z k)
    (by intro k m;dsimp only;rw [p.pointwise i k m];omega)
  have d := mono (p.fixedRows) (fun k => p.B i k*z k) (fun k => p.A i k*z k)
    (by intro k m;dsimp only;rw [p.pointwise i k m];omega)
  rw [← p.separate,← p.separate (fun k => p.B i k*z k)] at e;omega
theorem restrictNe (i : p.Active) :
    (fun j : p.Active => p.A i.val j.val)≠(fun j => p.B i.val j.val) := by
  intro e
  have d : p.A i.val≠p.B i.val := by simpa [testRow] using i.property
  apply d;funext j
  cases h : p.testRow j
  · have q : p.A j=p.B j := by simpa [testRow] using h
    rw [p.sa i.val j,p.sb i.val j,q]
  · exact congrFun e ⟨j,h⟩
theorem inhabited (n : p.A≠p.B) : 0<(p.movers).ls.length := by
  apply Classical.byContradiction;intro t
  apply n;funext i
  by_cases e : p.A i=p.B i
  · exact e
  · have r := (p.movers).all ⟨i,by simpa [testRow] using e⟩
    rw [List.length_eq_zero_iff.mp (by omega : (p.movers).ls.length=0)] at r;simp at r
def joined (i : p.Active) : W ⊕ V → Int
  | .inl x => p.C i.val x
  | .inr j => if p.testRow j then 0 else p.A i.val j
theorem mixedFixed (i j : V)
    (r : p.A j=p.B j) :
    S p.u.ls (fun k => p.A i k*p.A j k)=S p.u.ls (fun k => p.B i k*p.A j k) := by
  have x := p.path i j;have y := p.pathB i j
  rw [p.sa i j,r] at x;rw [p.sb i j] at y;rw [r];omega
theorem fixedJoin (i : p.Active) (k : V) (m : k∈p.fixedRows) :
    p.joined i (.inr k)=p.A i.val k ∧ p.joined i (.inr k)=p.B i.val k := by
  have r : p.testRow k=false := by simpa using (List.mem_filter.mp m).2
  simp [joined,r,p.pointwise i.val k m]
theorem congrS {X : Type} (l : List X) (x y : X → Int) (e : ∀ i ∈ l, x i=y i) : S l x=S l y := by
  apply Int.le_antisymm
  · exact mono _ _ _ (fun i m => by have := e i m;omega)
  · exact mono _ _ _ (fun i m => by have := e i m;omega)
theorem activeEq (i j : p.Active) : eqI i j=eqI i.val j.val := by
  by_cases d : i=j
  · subst j;simp [eqI]
  · have n : i.val≠j.val := fun e => d (Subtype.ext e)
    simp [eqI,d,n]
def border : List (W ⊕ V) := p.out.map Sum.inl++p.fixedRows.map Sum.inr
theorem splitPath (g : V → V → Int)
    (h : ∀ i j, S p.u.ls (fun k => g i k*g j k)+g i j+
      S p.out (fun w => p.C i w*p.C j w)=56*eqI i j+1) (i j : p.Active)
    (r : ∀ (u : p.Active) k, k∈p.fixedRows → p.joined u (.inr k)=g u.val k) :
    S p.movers.ls (fun k => g i.val k.val*g j.val k.val)+g i.val j.val+
    S p.border (fun x => p.joined i x*p.joined j x)=56*eqI i j+1 := by
  have z := h i.val j.val
  rw [← p.separate (fun k => g i.val k*g j.val k)] at z
  have e := congrS p.fixedRows
    (fun k => p.joined i (.inr k)*p.joined j (.inr k))
    (fun k => g i.val k*g j.val k) (fun k m => by dsimp only;rw [r i k m,r j k m])
  rw [activeEq,border,app,liftS _ Sum.inr,e,liftS]
  simp only [joined];omega
def restrict : Duel p.Active (W ⊕ V) where
  u := p.movers
  out := p.border
  A i j := p.A i.val j.val
  B i j := p.B i.val j.val
  C := p.joined
  ab i j := p.ab _ _
  bb i j := p.bb _ _
  cb i w := by
    cases w with
    | inl x => exact p.cb _ _
    | inr k => simp only [joined];split
               · exact Or.inl rfl
               · exact p.ab _ _
  sa i j := p.sa _ _
  sb i j := p.sb _ _
  da i := p.da _
  db i := p.db _
  degree i := by
    have e := congrS p.fixedRows (fun k => p.joined i (.inr k))
      (p.A i.val) (fun k m => (p.fixedJoin i k m).1)
    rw [border,app,liftS _ Sum.inr,e,liftS]
    simp only [joined]
    change _ + (S p.out (p.C i.val)+_) = _
    rw [Int.add_comm (S p.out _),← Int.add_assoc,p.separate,p.degree]
  equal i := by
    have e := p.cancelFixed i.val (fun _ => 1) (by
      simp only [Int.mul_one];exact p.equal _)
    simpa only [Int.mul_one] using e
  mixed i x := by
    cases x with
    | inl w => exact p.cancelFixed i.val (fun k => p.C k w) (p.mixed _ _)
    | inr j =>
      cases e : p.testRow j
      · have r : p.A j=p.B j := by simpa [testRow] using e
        simpa [joined,e,show ∀ k, p.A k j=p.A j k from fun k => p.sa k j] using
          p.cancelFixed i.val (p.A j) (p.mixedFixed i.val j r)
      · simp [joined,e]
  path i j := p.splitPath p.A p.path i j (fun u k m => (p.fixedJoin u k m).1)
  pathB i j := p.splitPath p.B p.pathB i j (fun u k m => (p.fixedJoin u k m).2)
theorem active : p.restrict.ActiveAll := p.restrictNe
theorem capped (h : ∀ i, p.restrict.d i≤29) : p.A=p.B := by
  apply Classical.byContradiction;intro n
  have s : p.restrict.Sparse := fun i j _ => Int.add_le_add (h i) (h j)
  obtain ⟨x,y,r,_⟩ := p.restrict.dichotomy s p.active (p.inhabited n)
  have := p.restrict.spent x;have := h x;have := r.left;omega
#print axioms capped
theorem translate (x y i : p.Active) :
    (exchange x y i).val=exchange x.val y.val i.val := by
  by_cases a : x.val=i.val <;> by_cases b : y.val=i.val <;> simp [exchange,Subtype.ext_iff,a,b]
theorem classify (s : p.restrict.Sparse) (n : p.A≠p.B) :
    p.movers.ls.length=114 ∧ ∃ x y, x≠y ∧ p.C x=p.C y ∧
    ∀ i j, p.A i j=p.B (exchange x y i) (exchange x y j) := by
  obtain ⟨x,y,h,g⟩ := p.restrict.dichotomy s p.active (p.inhabited n)
  refine ⟨h.size s p.active,x.val,y.val,fun e => h.ne (Subtype.ext e),?_,?_⟩
  · funext w;exact congrFun h.same (.inl w)
  have r : ∀ i j, p.testRow j=false → p.A i j=p.B (exchange x.val y.val i) j := by
    intro i j e
    have m : j ∈ p.fixedRows := List.mem_filter.mpr ⟨p.u.all _,by simp [e]⟩
    have a := p.fixedJoin x j m;have b := p.fixedJoin y j m
    have t : p.joined x (.inr j)=p.joined y (.inr j) := congrFun h.same (.inr j)
    unfold exchange;split
    · next eq => subst i;exact a.1.symm.trans (t.trans b.2)
    · split
      · next eq => subst i;exact b.1.symm.trans (t.symm.trans a.2)
      · exact p.pointwise i j m
  have f : ∀ i, p.testRow i=false → exchange x.val y.val i=i := by
    intro i e
    have a : x.val≠i := by intro z;subst i;rw [x.property] at e;contradiction
    have b : y.val≠i := by intro z;subst i;rw [y.property] at e;contradiction
    simp [exchange,a,b]
  intro i j
  cases a : p.testRow i
  · rw [f i a,p.sa,p.sb];exact r j i a
  cases b : p.testRow j
  · rw [f j b];exact r i j b
  have q := g ⟨i,a⟩ ⟨j,b⟩
  change p.A i j=p.B (exchange x y ⟨i,a⟩).val (exchange x y ⟨j,b⟩).val at q
  rw [p.translate,p.translate] at q;exact q
#print axioms classify
theorem anchored (s : p.restrict.Sparse) (a : ∀ i, p.d i≤55) : p.A=p.B := by
  apply Classical.byContradiction;intro n
  obtain ⟨x,y,h,_⟩ := p.restrict.dichotomy s p.active (p.inhabited n)
  have v : p.restrict.d x+S p.fixedRows (p.A x.val)=p.d x.val := p.separate _
  have := nn p.fixedRows (p.A x.val) (by intro k _;have := p.ab x.val k;omega)
  have := h.left;have := p.restrict.spent x;have := a x.val;omega
def closed (i : V) (f : V → Int) := f i+S p.u.ls (fun j => p.A i j*f j)
theorem closeMono (i : V) (f g : V → Int) (e : ∀ j, f j≤g j) :
    p.closed i f≤p.closed i g := by
  apply Int.add_le_add (e i);apply mono
  intro j _;rcases p.ab i j with a|a <;> simp [a,e j]
theorem closeAdd (i : V) (f g : V → Int) :
    p.closed i (fun j => f j+g j)=p.closed i f+p.closed i g := by
  unfold closed;simp only [Int.mul_add,add];omega
theorem closeScale (i : V) (a : Int) (f : V → Int) :
    p.closed i (fun j => a*f j)=a*p.closed i f := by
  unfold closed;rw [Int.mul_add,← scale]
  simp only [Int.mul_left_comm a]
theorem closeSum (i : V) (l : List Nat) (f : V → Nat → Int) :
    p.closed i (fun j => S l (f j))=S l (fun q => p.closed i (fun j => f j q)) := by
  unfold closed
  rw [add,swap l p.u.ls]
  simp only [scale]
theorem propagation (m : V → Int) (b : ∀ i, m i=0 ∨ m i=1)
    (f : ∀ i, m i=1 → p.A i=p.B i)
    (r : ∀ i, m i=0 → p.d i≤29+p.closed i m) : p.A=p.B := by
  have zero : ∀ i : p.Active, m i.val=0 := by
    intro i;rcases b i.val with h|h
    · exact h
    · have e := f i.val h;have := i.property;simp [testRow,e] at this
  apply p.capped;intro i
  have w := r i.val (zero i);unfold closed at w;rw [zero i] at w
  have t := p.separate (fun j => p.A i.val j*m j)
  have q := mono p.fixedRows (fun j => p.A i.val j*m j) (p.A i.val) (by
    intro j _;rcases p.ab i.val j with a|a <;> rcases b j with c|c <;> simp [a,c])
  have v : p.restrict.d i+S p.fixedRows (p.A i.val)=p.d i.val := p.separate _
  simp only [zero,Int.mul_zero,constant,Int.add_zero] at t;omega
theorem freeze (D : Int) (deg : ∀ i, p.d i≤D) (i : V)
    (g : V → Int) (b : ∀ j, g j=0 ∨ g j=1) (a : g i=1)
    (h : ∀ j, p.loss i j=1 → g j=1) (k : p.closed i g≤57-D) :
    p.A i=p.B i := by
  apply Classical.byContradiction;intro n
  obtain ⟨j,e⟩ := p.exist i n
  have r := mono p.u.ls (p.loss i) (fun l => p.A i l*g l) (by
    intro l _;rcases p.lb i l with u|u
    · rcases p.ab i l with v|v <;> rcases b l with w|w <;> simp [u,v,w]
    · simp [u,h l u,(p.facts i l u).1])
  change p.t i≤_ at r
  unfold closed at k;have := p.price i j e;have := deg j;omega
theorem cut (m : V → Int) (b : ∀ i, m i=0 ∨ m i=1)
    (deg : ∀ i, p.d i≤40)
    (rangeM : ∀ i, 11≤p.closed i m ∧ p.closed i m≤17)
    (known : ∀ i j, m i=1 → m j=0 → p.A i j=1 → p.B i j=1) :
    p.A=p.B := by
  apply p.propagation m b
  · intro i a
    apply p.freeze 40 deg i m b a _ (rangeM i).2
    intro j e
    rcases b j with t|t
    · have := known i j a t (p.facts i j e).1;have := (p.facts i j e).2.1;omega
    · exact t
  · intro i _;have := deg i;have := rangeM i;omega
#print axioms cut
def affine : List Nat := [8,12,15,17,24,27,28,29,34,35,40,41,42,45,47]
def red : List Nat := [1,2,4,6,10,11,12,14]
def blue : List Nat := [16,17,18,20,23,28,34,39]
def gold : List Nat := [40,43,44,46,48,51,52,55]
def mask := red++blue++gold
def X (n : Nat) := if n<49 then 1 else 0
def Y (n : Nat) := if n<49 then n/7 else if n<56 then 1 else 0
def Z (n : Nat) := if n<49 then n%7 else if n<56 then n-49 else 1
def hit (l q : Nat) : Int := if (X l*X q+Y l*Y q+Z l*Z q)%7=0 then 1 else 0
set_option maxRecDepth 8000
theorem charts : affine.length=15 ∧ affine.Nodup ∧ (∀ q ∈ affine, q<49) ∧
    mask.length=24 ∧ mask.Nodup ∧ (∀ q ∈ mask, q<57) := by decide +kernel
theorem checkLines : ∀ l ∈ List.range 57,
    S affine (hit l)≤3 ∧ 1≤S mask (hit l) ∧ S mask (hit l)≤5 ∧
    S (List.range 57) (hit l)=8 := by decide +kernel
#print axioms checkLines
def tag (a q : Nat) : Int := if a=q then 1 else 0
theorem tagBit (l : List Nat) (n : l.Nodup) (a : Nat) :
    S l (tag a)=0 ∨ S l (tag a)=1 := by
  induction l with
  | nil => simp [S]
  | cons i l ih =>
    obtain ⟨b,c⟩ := List.nodup_cons.mp n
    change tag a i+S l (tag a)=0 ∨ tag a i+S l (tag a)=1
    by_cases e : a=i
    · subst a
      have v : S l (tag i)=S l (fun _ => 0) := congrS _ _ _ (by
        intro j m;have t : i≠j := by intro h;subst j;contradiction
        simp [tag,t])
      simp [v,constant,tag]
    · simpa [tag,e] using ih c
structure AffineChart (p : Duel V W) where
  label : V → Nat
  parent : V → Nat
  traceLine : V → Nat
  bound : ∀ i, traceLine i<57
  degree : ∀ i, p.d i=40
  size : p.u.ls.length=2352
  fibre : ∀ q, q<49 → S p.u.ls (fun j => tag (label j) q)=48
  partition : ∀ i q, q<49 → p.closed i (fun j => tag (label j) q)+
    tag (parent i) q+hit (traceLine i) q=1
namespace AffineChart
variable {p} (a : AffineChart p)
def mark (i : V) := S affine (tag (a.label i))
theorem count : S p.u.ls a.mark=720 ∧ S p.u.ls (fun i => 1-a.mark i)=1632 := by
  have h : S p.u.ls a.mark=720 := by
    unfold mark;rw [swap,congrS _ _ (fun _ => 48) (fun q m => a.fibre q (charts.2.2.1 q m)),
      constant,charts.1];decide
  rw [sub,h,constant,a.size];decide
theorem interval (i : V) : 11≤p.closed i a.mark ∧ p.closed i a.mark≤15 := by
  have h := congrS affine (fun q => p.closed i (fun j => tag (a.label j) q)+
    tag (a.parent i) q+hit (a.traceLine i) q) (fun _ => 1)
    (fun q m => a.partition i q (charts.2.2.1 q m))
  rw [add,add,← closeSum,constant,charts.1] at h
  have u := tagBit affine charts.2.1 (a.parent i)
  have v := (checkLines _ (List.mem_range.mpr (a.bound i))).1
  have w := nn affine (hit (a.traceLine i)) (by intro q _;unfold hit;split <;> decide)
  unfold mark;omega
theorem determine (known : ∀ i j, a.mark i=1 → a.mark j=0 → p.A i j=1 → p.B i j=1) :
    p.A=p.B := by
  apply p.cut a.mark (fun i => tagBit affine charts.2.1 _) (fun i => by rw [a.degree];omega) _ known
  intro i;have := a.interval i;omega
#print axioms determine
end AffineChart
structure Plane (p : Duel V W) where
  col : Nat → W
  degree : ∀ i, p.d i=49
  size : p.u.ls.length=2850
  spread : ∀ i q, q<57 → p.closed i (fun j => p.C j (col q))=1
  multiplicity : ∀ q, q<57 → S p.u.ls (fun j => p.C j (col q))=57
  sectionType : ∀ i, (∃ q, q<57 ∧ ∀ t, t<57 → p.C i (col t)=tag q t) ∨
    (∃ l, l<57 ∧ ∀ t, t<57 → p.C i (col t)=hit l t)
namespace Plane
variable {p} (a : Plane p)
def score (l : List Nat) (i : V) := S l (fun q => p.C i (a.col q))
def mark (i : V) : Int := if a.score mask i=0 then 0 else 1
def colour (i : V) : Nat :=
  if a.score red i≠0 then 1 else if a.score blue i≠0 then 2 else
  if a.score gold i≠0 then 3 else 0
def group (k : Nat) := if k=1 then red else if k=2 then blue else gold
theorem valid (l : List Nat) (i : V) : 0≤a.score l i := by
  apply nn;intro q _;have := p.cb i (a.col q);omega
theorem sumStar (l : List Nat) (b : ∀ q ∈ l, q<57) (i : V) :
    p.closed i (a.score l)=l.length := by
  unfold score;rw [closeSum,congrS _ _ (fun _ => 1) (fun q m => a.spread i q (b q m)),
    constant,Int.mul_one]
theorem total (l : List Nat) (b : ∀ q ∈ l, q<57) :
    S p.u.ls (a.score l)=l.length*57 := by
  unfold score;rw [swap,congrS _ _ (fun _ => 57) (fun q m => a.multiplicity q (b q m)),
    constant]
theorem profile (i : V) :
    7*a.score mask i+4≤7*a.mark i+4*a.score (List.range 57) i ∧
    a.mark i≤a.score mask i := by
  have m := charts.2.2.2.2.2
  rcases a.sectionType i with ⟨q,b,e⟩|⟨l,b,e⟩
  · have v : a.score mask i=S mask (tag q) := congrS _ _ _ (fun j h => e j (m j h))
    have w : a.score (List.range 57) i=S (List.range 57) (tag q) :=
      congrS _ _ _ (fun j h => e j (List.mem_range.mp h))
    have t : S (List.range 57) (tag q)=1 := by
      have u : ∀ j, tag q j=eqI q j := by
        intro j;by_cases r : q=j <;> simp [tag,eqI,r]
      rw [funext u]
      have z := deltaAux (List.range 57) List.nodup_range q (fun _ => 1)
      simpa [List.mem_range,b] using z
    have := tagBit mask charts.2.2.2.2.1 q
    unfold mark;split <;> omega
  · have v : a.score mask i=S mask (hit l) := congrS _ _ _ (fun j h => e j (m j h))
    have w : a.score (List.range 57) i=S (List.range 57) (hit l) :=
      congrS _ _ _ (fun j h => e j (List.mem_range.mp h))
    have := checkLines l (List.mem_range.mpr b)
    unfold mark;split <;> omega
theorem bounds (i : V) : 20≤p.closed i a.mark := by
  have h := p.closeMono i (fun j => 7*a.score mask j+4)
    (fun j => 7*a.mark j+4*a.score (List.range 57) j) (fun j => (a.profile j).1)
  have c : p.closed i (fun _ => 4)=200 := by
    unfold closed;rw [right];have t := a.degree i;unfold d at t;dsimp only;omega
  rw [closeAdd,closeAdd,closeScale,closeScale,closeScale,c,
    a.sumStar mask charts.2.2.2.2.2,a.sumStar _ (fun _ h => List.mem_range.mp h),
    List.length_range,charts.2.2.2.1] at h;omega
theorem select (i : V) (h : a.mark i=1) : 1≤a.score (group (a.colour i)) i := by
  have r := a.valid red i;have b := a.valid blue i;have g := a.valid gold i
  have t : a.score mask i=a.score red i+a.score blue i+a.score gold i := by
    unfold score mask;rw [app,app]
  unfold mark at h
  unfold colour;split
  · change 1≤a.score red i;omega
  · split
    · change 1≤a.score blue i;omega
    · split
      · change 1≤a.score gold i;omega
      · split at h <;> omega
theorem small (k : Nat) (i : V) : p.closed i (a.score (group k))=8 := by
  have h := charts.2.2.2.2.2
  simp only [mask,List.mem_append] at h
  unfold group;split
  · rw [a.sumStar _ (fun q m => h q (.inl (.inl m)))];rfl
  · split
    · rw [a.sumStar _ (fun q m => h q (.inl (.inr m)))];rfl
    · rw [a.sumStar _ (fun q m => h q (.inr m))];rfl
theorem determine (known : ∀ i j, a.mark i=1 → a.colour i≠a.colour j →
    p.A i j=1 → p.B i j=1) : p.A=p.B := by
  apply p.propagation a.mark (by intro i;unfold mark;split <;> simp)
  · intro i m
    let g := fun j => tag (a.colour i) (a.colour j)
    apply p.freeze 49 (by intro j;rw [a.degree];omega) i g
      (by intro j;unfold g tag;split <;> simp) (by simp [g,tag])
    · intro j e
      have r : a.colour i=a.colour j := by
        apply Classical.byContradiction;intro d
        have := known i j m d (p.facts i j e).1;have := (p.facts i j e).2.1;omega
      simp [g,tag,r]
    · have z : a.colour i≠0 := by
        have w : a.score mask i=a.score red i+a.score blue i+a.score gold i := by
          unfold score mask;rw [app,app]
        unfold mark at m;unfold colour;split <;> try split
        all_goals try split
        all_goals split at m <;> omega
      have t := p.closeMono i g (a.score (group (a.colour i))) (by
        intro j;unfold g tag;split
        · next u =>
            rw [u]
            have v : a.mark j=1 := by
              have w : a.score mask j=a.score red j+a.score blue j+a.score gold j := by
                unfold score mask;rw [app,app]
              have := a.valid red j;have := a.valid blue j;have := a.valid gold j
              rw [u] at z
              unfold mark;split
              · have r : a.score red j=0 := by omega
                have b : a.score blue j=0 := by omega
                have d : a.score gold j=0 := by omega
                simp [colour,r,b,d] at z
              · rfl
            exact a.select j v
        · exact a.valid _ _)
      rw [a.small] at t;exact t
  · intro i _;have := a.degree i;have := a.bounds i;omega
#print axioms determine
end Plane
theorem oneSide (h : ∀ i j, p.loss i j=1 → p.d i+p.d j≤58) : p.Sparse := by
  let F := fun i j => p.loss i j*(p.d i+p.d j)
  let G := fun i j => p.gain i j*(p.d i+p.d j)
  have id : ∀ (L : V → V → Int), (∀ i j, L i j=L j i) →
      (∀ i, S p.u.ls (L i)=p.t i) →
      S p.u.ls (fun i => S p.u.ls (fun j => L i j*(p.d i+p.d j)))=
      S p.u.ls (fun i => p.t i*p.d i)+S p.u.ls (fun i => p.t i*p.d i) := by
    intro L sym row
    simp only [Int.mul_add,add,right,row]
    rw [swap p.u.ls p.u.ls (fun i j => L i j*p.d j)]
    congr 1;congr 1;funext i;rw [right]
    have e : (fun j => L j i)=L i := funext (fun j => sym j i)
    rw [e,row]
  have u : S p.u.ls (fun i => S p.u.ls (F i))=S p.u.ls (fun i => S p.u.ls (G i)) :=
    (id p.loss p.revLoss (fun _ => rfl)).trans (id p.gain p.flip.revLoss p.gainSum).symm
  have v : ∀ i, S p.u.ls (F i)=p.t i*58 := by
    intro i;unfold t;rw [← right];congr 1;funext j;unfold F
    rcases p.lb i j with e|e
    · simp [e]
    · have := h i j e;have := p.strict i j e;have := p.spent i;have := p.spent j
      rw [show p.d i+p.d j=58 by omega]
  have w : ∀ i j, p.gain i j*58≤G i j := by
    intro i j;unfold G
    rcases p.gb i j with e|e
    · simp [e]
    · have := p.flip.strict i j e;have := p.spent i;have := p.spent j
      have := p.flipped i;have := p.flipped j;rw [e,Int.one_mul,Int.one_mul];omega
  have r := extSum p.u _ _ (fun i => by
    rw [v,← p.gainSum,← right];exact mono _ _ _ (fun j _ => w i j)) u
  intro i j e
  rcases p.ab i j with a|a
  · have b := p.gained i j a (by have := p.bb i j;omega)
    have z := congrFun r i;rw [v,← p.gainSum,← right] at z
    have l := congrFun (extSum p.u _ _ (w i) z) j
    unfold G at l;rw [b,Int.one_mul,Int.one_mul] at l;omega
  · exact h i j (p.lose i j a (by have := p.bb i j;omega))
theorem obstruction (a : ∀ i, p.d i≤55) (n : p.A≠p.B) :
    ∃ i j, p.restrict.loss i j=1 ∧ 59≤p.restrict.d i+p.restrict.d j := by
  apply Classical.byContradiction;intro no
  apply n;apply p.anchored _ a;apply p.restrict.oneSide
  intro i j e;apply Classical.byContradiction;intro b;exact no ⟨i,j,e,by omega⟩
#print axioms obstruction
/- Sharpness within the two census tests.  L is the line set,
   n is its intersection vector and k the marked point count. -/
theorem affineMin (L : List V) (n : V → Int) (k : Int) (k0 : 12≤k)
    (h : ∀ i ∈ L, 0≤n i ∧ n i≤k-12)
    (flags : S L n=8*k) (pairs : S L (fun i => n i*(n i-1))=k*(k-1)) :
    15≤k := by
  apply Classical.byContradiction;intro e
  have t := mono L (fun i => n i*(n i-1)) n (by
    intro i m;dsimp only;have := h i m
    have := Int.mul_le_mul_of_nonneg_left (show n i-1≤1 by omega) (show 0≤n i by omega)
    omega)
  rw [pairs,flags] at t
  have z := Int.mul_le_mul_of_nonneg_left (show 11≤k-1 by omega) (show 0≤k by omega)
  rw [Int.mul_comm k 11] at z;omega
theorem blockingMin (L : List V) (n : V → Int) (k : Int) (k0 : 20≤k)
    (h : ∀ i ∈ L, 1≤n i ∧ n i≤k-19)
    (flags : S L n=8*k) (pairs : S L (fun i => n i*(n i-1))=k*(k-1))
    (size : L.length=57)
    (pencil : ∀ i ∈ L, ∃ r : List V, (∀ j ∈ r, j∈L ∧ j≠i) ∧
      S r (fun j => n j-1)=k-1) : 24≤k := by
  apply Classical.byContradiction;intro e
  have cap : k=23 := by
    by_cases q : k=23
    · exact q
    have t := mono L (fun i => n i*(n i-1)) (fun i => 2*n i) (by
      intro i m;dsimp only;have := h i m
      have z := Int.mul_le_mul_of_nonneg_left (show n i-1≤2 by omega) (show 0≤n i by omega)
      rw [Int.mul_comm (n i) 2] at z;omega)
    rw [pairs,scale,flags] at t
    have z := Int.mul_le_mul_of_nonneg_left (show 19≤k-1 by omega) (show 0≤k by omega)
    rw [Int.mul_comm k 19] at z;omega
  subst k
  let b := fun i => 4*n i-n i*(n i-1)-4
  have z : S L b=2 := by unfold b;rw [sub,sub,scale,flags,pairs,constant,size];decide
  have v : ∀ i ∈ L, b i=0 ∨ b i=2 := by
    intro i m;have := h i m
    have : n i=1 ∨ n i=2 ∨ n i=3 ∨ n i=4 := by omega
    rcases this with a|a|a|a <;> simp [b,a]
  have r : ∃ i ∈ L, b i=2 := by
    apply Classical.byContradiction;intro no
    have w := congrS L b (fun _ => 0) (by
      intro i m;exact (v i m).resolve_right (fun d => no ⟨i,m,d⟩))
    rw [constant] at w;omega
  obtain ⟨i,m,d⟩ := r
  obtain ⟨R,a,t⟩ := pencil i m
  have u : ∀ j ∈ R, n j=1 ∨ n j=4 := by
    intro j l
    obtain ⟨g,f⟩ := a j l
    let w := fun x => 2*eqI i x+2*eqI j x
    have l1 := h j g
    by_cases y : n j=2 ∨ n j=3
    · have o : b j=2 := by rcases y with y|y <;> simp [b,y]
      have ge := mono L w b (by
        intro x hx;have := v x hx
        by_cases s : i=x
        · subst x;simp [w,eqI,f,d]
        by_cases q : j=x
        · subst x;simp [w,eqI,s,o]
        simp [w,eqI,s,q];omega)
      have one : ∀ x ∈ L, 1≤S L (eqI x) := by
        intro x hx
        have c := term L (eqI x) (by intro y _;unfold eqI;split <;> decide) x hx
        simpa [eqI] using c
      unfold w at ge;rw [add,scale,scale] at ge
      have := one i m;have := one j g;omega
    · omega
  have y := congrS R (fun j => n j-1) (fun j => 3*((n j-1)/3)) (by
    intro j l;dsimp only;rcases u j l with q|q <;> rw [q] <;> decide)
  rw [scale,t] at y;omega
#print axioms affineMin
#print axioms blockingMin
/- The unbordered case uses only the two graph equations. -/
structure Moore (V : Type) (u : Universe V) where
  edge : V → V → Int
  binary : ∀ i j, edge i j=0 ∨ edge i j=1
  symm : ∀ i j, edge i j=edge j i
  zero : ∀ i, edge i i=0
  regular : ∀ i, S u.ls (edge i)=57
  paths : ∀ i j, S u.ls (fun k => edge i k*edge j k)+edge i j=56*eqI i j+1
namespace Moore
variable {u : Universe V} (g h : Moore V u)
def compare : Duel V Empty where
  u := u
  out := []
  A := g.edge
  B := h.edge
  C := fun _ _ => 0
  ab := g.binary
  bb := h.binary
  cb := fun _ _ => Or.inl rfl
  sa := g.symm
  sb := h.symm
  da := g.zero
  db := h.zero
  degree i := by rw [g.regular];rfl
  equal i := (g.regular i).trans (h.regular i).symm
  mixed _ w := nomatch w
  path i j := by rw [g.paths];simp [S]
  pathB i j := by rw [h.paths];simp [S]
theorem rigidity (n : g.edge≠h.edge) :
    (∃ i j, (g.compare h).restrict.loss i j=1 ∧
      59≤(g.compare h).restrict.d i+(g.compare h).restrict.d j) ∨
    ((g.compare h).movers.ls.length=114 ∧ ∃ x y, x≠y ∧
      ∀ i j, g.edge i j=h.edge (exchange x y i) (exchange x y j)) := by
  by_cases z : ∃ i j, (g.compare h).restrict.loss i j=1 ∧
      59≤(g.compare h).restrict.d i+(g.compare h).restrict.d j
  · exact Or.inl z
  have s := (g.compare h).restrict.oneSide (by
    intro i j e;apply Classical.byContradiction;intro a;exact z ⟨i,j,e,by omega⟩)
  obtain ⟨m,x,y,b,_,t⟩ := (g.compare h).classify s n
  exact Or.inr ⟨m,x,y,b,t⟩
#print axioms rigidity
end Moore
#print axioms AffineChart.count
#print axioms Plane.total
#print axioms charts
end Duel
end
end Residue
