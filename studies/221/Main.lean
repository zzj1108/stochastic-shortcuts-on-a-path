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

variable {P : Type}
structure Test (V P : Type) where
  u : Universe V
  p : Universe P
  k : Int
  t : Int
  range : 0 ≤ k ∧ k ≤ 48
  size : (u.ls.length:Int)=56*t
  M : V → V → Int
  Y : V → P → Int
  mb : ∀ i j, M i j=0 ∨ M i j=1
  yb : ∀ i a, Y i a=0 ∨ Y i a=1
  sym : ∀ i j, M i j=M j i
  diag : ∀ i, M i i=1
  weight : ∀ i, S u.ls (M i)=56
  degree : ∀ i, S p.ls (Y i)=56-k
  linear : ∀ i j, i≠j → S p.ls (fun a => Y i a*Y j a) ≤ 1
  cover : ∀ i a, S u.ls (fun j => M i j*Y j a)=1
namespace Test
variable (g : Test V P)
def dot (i j : V) := S g.u.ls (fun w => g.M i w*g.M j w)
def hits (i j : V) := S g.p.ls (fun a => g.Y i a*g.Y j a)
def same (i j : V) : Int := if g.M i=g.M j then 1 else 0
def mult (i : V) := S g.u.ls (g.same i)
theorem col (a : P) : S g.u.ls (fun j => g.Y j a)=g.t := by
  have h := congrArg (S g.u.ls) (funext (fun i => g.cover i a))
  rw [swap,constant,g.size] at h
  have c : ∀ j, S g.u.ls (fun i => g.M i j)=56 := by
    intro j;rw [← g.weight j];exact congrArg _ (funext fun i => g.sym i j)
  simp only [right,c,scale] at h
  omega
theorem diagonal (i : V) : g.dot i i=56 ∧ g.hits i i=56-g.k := by
  constructor
  · rw [← g.weight i];apply congrArg (S g.u.ls);funext j
    rcases g.mb i j with a|a <;> simp [a]
  · rw [← g.degree i];apply congrArg (S g.p.ls);funext j
    rcases g.yb i j with a|a <;> simp [a]
theorem hitNN (i j : V) : 0≤g.hits i j := by
  apply nn;intro a _
  rcases g.yb i a with b|b <;> rcases g.yb j a with c|c <;> simp [b,c]
theorem exclusive (i j : V) (d : i≠j) (h : 0<g.hits i j) :
    ∀ w, g.M i w+g.M j w ≤ 1 := by
  obtain ⟨a,r⟩ := pick g.p (fun a => g.Y i a*g.Y j a) (by
    intro a;rcases g.yb i a with b|b <;> rcases g.yb j a with c|c <;> simp [b,c]) h
  intro w
  rw [g.sym i w,g.sym j w]
  by_cases e : g.M w i=1 ∧ g.M w j=1
  · have q : g.Y i a=1 ∧ g.Y j a=1 := by
      change g.Y i a*g.Y j a=1 at r
      rcases g.yb i a with b|b <;> rcases g.yb j a with c|c <;> simp [b,c] at r ⊢
    have l := atLeastTwo g.u (fun z => g.M w z*g.Y z a) (by
      intro z;rcases g.mb w z with b|b <;> rcases g.yb z a with c|c <;> simp [b,c])
      i j d (by simp [e.1,q.1]) (by simp [e.2,q.2])
    rw [g.cover] at l;omega
  · have := g.mb w i;have := g.mb w j;omega
theorem scan (i j : V) :
    S g.u.ls (fun w => g.M j w*g.hits i w)=56-g.k := by
  unfold hits
  simp only [← scale]
  rw [swap]
  have eq : ∀ w a, g.M j w*(g.Y i a*g.Y w a)=g.Y i a*(g.M j w*g.Y w a) := by
    intro w a;exact Int.mul_left_comm _ _ _
  simp only [eq,scale,g.cover,Int.mul_one,g.degree]
theorem gap (i j : V) (e : g.M i≠g.M j) : g.dot i j ≤ g.k := by
  obtain ⟨v,a,b⟩ : ∃ v, g.M i v=1 ∧ g.M j v=0 := by
    apply Classical.byContradiction;intro n
    apply e;apply extSum g.u _ _ _ (by rw [g.weight,g.weight])
    intro v;have := g.mb i v;have := g.mb j v
    have : ¬(g.M i v=1 ∧ g.M j v=0) := fun h => n ⟨v,h⟩
    omega
  have h := mono g.u.ls (fun w => g.M i w*g.M j w + g.M j w*g.hits v w) (g.M j) (by
    intro w _
    rcases g.mb j w with c|c
    · simp [c]
    have d : v≠w := fun l => by subst w;omega
    have l : g.hits v w ≤ 1 := g.linear v w d
    have t : g.M i w + g.hits v w ≤ 1 := by
      by_cases m : 0<g.hits v w
      · have z := g.exclusive v w d m i
        rw [g.sym v i,g.sym w i] at z;omega
      · have := g.mb i w;omega
    simpa only [c,Int.mul_one,Int.one_mul] using t)
  rw [add,g.scan,g.weight] at h
  unfold dot;omega
theorem total (i : V) :
    S g.u.ls (g.dot i)=3136 ∧ S g.u.ls (g.hits i)=g.t*(56-g.k) := by
  constructor
  · unfold dot;rw [swap]
    have c : ∀ j, S g.u.ls (fun w => g.M w j)=56 := by
      intro j;rw [← g.weight j];exact congrArg _ (funext fun w => g.sym w j)
    simp only [scale,c,right,g.weight];decide
  · unfold hits;rw [swap];simp only [scale,g.col,right,g.degree];exact Int.mul_comm _ _
theorem twins (i j : V) (e : g.M i j=1) (n : g.M i≠g.M j) :
    g.mult i + g.mult j ≤ g.k := by
  have h := mono g.u.ls (fun w => g.same i w+g.same j w)
    (fun w => g.M i w*g.M j w) (by
      intro w _
      by_cases a : g.M i=g.M w
      · have b : g.M j≠g.M w := fun t => n (a.trans t.symm)
        have r := congrFun a j
        rw [g.sym w j] at r
        simp [same,a,b,g.diag,← r,e]
      by_cases b : g.M j=g.M w
      · have r := congrFun b i
        rw [g.sym w i,g.sym j i] at r
        simp [same,a,b,g.diag,← r,e]
      rcases g.mb i w with l|l <;> rcases g.mb j w with p|p <;> simp [same,a,b,l,p])
  rw [add] at h;exact Int.le_trans h (g.gap i j n)
theorem positive (i : V) : 1 ≤ g.mult i := by
  have z := term g.u.ls (g.same i) (by intro j _;unfold same;split <;> decide) i (g.u.all i)
  simpa [mult,same] using z
theorem upper (i : V) (l : g.k ≤ 12) :
    3136+12*(g.t*(56-g.k)) ≤ 56*g.t*12 + 44*g.mult i + 672 := by
  have w := mono g.u.ls (fun j => g.dot i j+12*g.hits i j)
    (fun j => 12+44*g.same i j+672*eqI i j) (by
      intro j _
      by_cases h : i=j
      · subst j;simp only [(g.diagonal i).1,(g.diagonal i).2,eqI,same,if_true];have := g.range;omega
      have b : g.hits i j ≤ 1 := g.linear i j h
      by_cases q : 0<g.hits i j
      · have a := g.exclusive i j h q
        have z : g.dot i j=0 := by
          have r : (fun v => g.M i v*g.M j v)=(fun _ : V => (0:Int)) := by
            funext v;have := a v
            rcases g.mb i v with u|u <;> rcases g.mb j v with t|t <;> simp [u,t] <;> omega
          unfold dot;rw [r,constant,Int.mul_zero]
        simp only [z,eqI,if_neg h,same];split <;> omega
      by_cases e : g.M i=g.M j
      · have z : g.dot i j=56 := by unfold dot;rw [← e];exact (g.diagonal i).1
        simp only [z,eqI,if_neg h,same,if_pos e];omega
      · have := g.gap i j e
        simp only [eqI,if_neg h,same,if_neg e];omega)
  rw [add,scale,(g.total i).1,(g.total i).2,add,add,constant,g.size,scale,scale,deltaOne] at w
  unfold mult;omega
def Split := ∃ i j, g.M i j=1 ∧ g.M i≠g.M j
theorem globalBound (e : g.Split) (s : g.t ≤ g.k+1) : 13 ≤ g.k := by
  obtain ⟨i,j,a,b⟩ := e
  apply Classical.byContradiction;intro n
  have l : g.k ≤ 12 := by omega
  have h := g.upper i l
  have z := g.twins i j a b
  have := g.positive j
  have f := g.size
  have m := Int.mul_le_mul_of_nonneg_left (show (44:Int) ≤ 56-g.k by omega)
    (show 0 ≤ g.t by omega)
  rw [Int.mul_comm g.t 44] at m
  omega
def opp (i j : V) := ∀ w, g.M i w+g.M j w=1
theorem partner (h : g.t=2) (i j : V) (n : i≠j) (q : 0<g.hits i j) : g.opp i j := by
  have e := extSum g.u (fun w => g.M i w+g.M j w) (fun _ => 1) (g.exclusive i j n q)
    (by rw [add,g.weight,g.weight,constant,g.size,h];decide)
  exact fun w => congrFun e w
def other (i j : V) := g.hits i j-(56-g.k)*eqI i j
theorem otherBit (i j : V) : g.other i j=0 ∨ g.other i j=1 := by
  by_cases e : i=j
  · subst j;simp [other,eqI,(g.diagonal i).2]
  have := g.hitNN i j
  have : g.hits i j ≤ 1 := g.linear i j e
  simp [other,eqI,e];omega
theorem otherMass (i : V) (h : g.t=2) : S g.u.ls (g.other i)=56-g.k := by
  unfold other
  rw [sub,(g.total i).2,scale,deltaOne,h];omega
theorem otherOpp (i j : V) (h : g.t=2) (e : g.other i j=1) : g.opp i j := by
  by_cases n : i=j
  · subst j;simp [other,eqI,(g.diagonal i).2] at e
  · apply g.partner h i j n;simp [other,eqI,n] at e;omega
theorem large (h : g.t=2) (i : V) : 56-g.k ≤ g.mult i := by
  obtain ⟨j,c⟩ := pick g.u (g.other i) (g.otherBit i) (by rw [g.otherMass i h];have := g.range;omega)
  have r := g.otherOpp i j h c
  rw [← g.otherMass j h]
  apply mono
  intro w _
  rcases g.otherBit j w with a|a
  · rw [a];unfold same;split <;> decide
  have q := g.otherOpp j w h a
  have e : g.M i=g.M w := by funext z;have := q z;have := r z;omega
  simp [a,same,e]
theorem triple (i j z : V) (a : g.M i j=1) (b : g.M i z=1) (c : g.M j z=0) :
    g.mult i+g.mult j+g.mult z ≤ 56 := by
  have ij : g.M i≠g.M j := fun e => by rw [e,c] at b;contradiction
  have iz : g.M i≠g.M z := fun e => by rw [e,g.sym z j,c] at a;contradiction
  have jz : g.M j≠g.M z := fun e => by rw [e,g.diag] at c;contradiction
  have h := mono g.u.ls (fun w => g.same i w+g.same j w+g.same z w) (g.M i) (by
    intro w _
    have f : ∀ x, g.M i x=1 → g.M x=g.M w → g.M i w=1 := by
      intro x l e;rw [g.sym,e.symm,g.sym,l]
    by_cases d : g.M i=g.M w
    · have m := f i (g.diag i) d
      simp [same,← d,Ne.symm ij,Ne.symm iz,m]
    by_cases e : g.M j=g.M w
    · have m := f j a e
      have t : g.M z≠g.M w := fun u => jz (e.trans u.symm)
      simp [same,d,e,t,m]
    by_cases l : g.M z=g.M w
    · have m := f z b l;simp [same,d,e,l,m]
    simp only [same,if_neg d,if_neg e,if_neg l];have := g.mb i w;omega)
  rw [add,add,g.weight] at h;exact h
theorem threshold (h : g.t=2) (s : g.Split) : 38 ≤ g.k := by
  obtain ⟨i,j,a,n⟩ := s
  obtain ⟨z,b,c⟩ : ∃ z, g.M i z=1 ∧ g.M j z=0 := by
    apply Classical.byContradiction;intro no
    apply n;apply extSum g.u _ _ _ (by rw [g.weight,g.weight])
    intro z;have := g.mb i z;have := g.mb j z
    have : ¬(g.M i z=1 ∧ g.M j z=0) := fun r => no ⟨z,r⟩
    omega
  have := g.triple i j z a b c
  have := g.large h i;have := g.large h j;have := g.large h z
  omega
end Test
#print axioms Test.threshold
#print axioms Test.globalBound

/- Removing a complete component. The mask is a row of M in that component. -/
structure Ambient (W : Type) where
  u : Universe W
  N : W → W → Int
  M : W → W → Int
  size : u.ls.length=2744
  ns : ∀ i j, N i j=N j i
  ms : ∀ i j, M i j=M j i
  nd : ∀ i, S u.ls (N i)=48
  mb : ∀ i j, M i j=0 ∨ M i j=1
  md : ∀ i, S u.ls (M i)=56
  refl : ∀ i, M i i=1
  nb : ∀ i j, N i j=0 ∨ N i j=1
  dis : ∀ i j, M i j=1 → N i j=0
  far : ∀ i j k, M i j=1 → N k i=1 → N k j=1 → i=j
  commute : ∀ i j, prod u M N i j = prod u N M i j
namespace Ambient
variable (a : Ambient W)
def Good (r : W) := ∀ j, a.M r j=1 → a.M r=a.M j
def load (r i : W) := S a.u.ls (fun j => a.M r j*a.N i j)
theorem cap (r : W) (e : a.Good r) (i : W) : a.load r i ≤ 1-a.M r i := by
  have bit : ∀ j, a.M r j*a.N i j=0 ∨ a.M r j*a.N i j=1 := by
    intro j;rcases a.mb r j with b|b <;> rcases a.nb i j with c|c <;> simp [b,c]
  have use : ∀ j, a.M r j*a.N i j=1 → a.M r j=1 ∧ a.N i j=1 := by
    intro j h;rcases a.mb r j with b|b <;> rcases a.nb i j with c|c <;> simp [b,c] at h ⊢
  rcases a.mb r i with b|b
  · apply Classical.byContradiction;intro n
    obtain ⟨j,k,d,x,y⟩ := two a.u _ bit (by unfold load at n;omega)
    obtain ⟨l,m⟩ := use j x
    obtain ⟨s,t⟩ := use k y
    exact d (a.far j k i (by rw [← e j l,s]) m t)
  · have z : (fun j => a.M r j*a.N i j)=(fun _ : W => (0:Int)) := by
      funext j;apply (bit j).resolve_right;intro h
      obtain ⟨l,m⟩ := use j h
      have := a.dis i j (by rw [← e i b,l]);omega
    unfold load;rw [z,constant];omega
theorem saturation (r : W) (e : a.Good r) :
    ∀ i, a.load r i=1-a.M r i := by
  have q := extSum a.u (a.load r) (fun i => 1-a.M r i) (a.cap r e) (by
    unfold load
    rw [swap,sub,constant,a.size,a.md]
    have c : ∀ j, S a.u.ls (fun i => a.N i j)=48 := by
      intro j;rw [← a.nd j];exact congrArg _ (funext fun i => a.ns i j)
    simp only [scale,c,right,a.md];decide)
  exact fun i => congrFun q i
theorem newColumn (r : W) (e : a.Good r) (i : W) (b : a.M r i=0) :
    S a.u.ls (fun j => a.M i j*a.N j r)=1 := by
  have z := a.commute i r
  have q : prod a.u a.N a.M i r = a.load r i := by
    apply congrArg (S a.u.ls);funext j;rw [a.ms j r,Int.mul_comm]
  rw [q,a.saturation r e,b] at z;exact z
end Ambient

structure Patch (W V P : Type) (a : Ambient W) where
  u : Universe V
  p : Universe P
  f : V → W
  inj : ∀ i j, f i=f j → i=j
  closed : ∀ i, S u.ls (fun j => a.M (f i) (f j))=56
  t : Int
  size : (u.ls.length:Int)=56*t
  k : Int
  range : 0 ≤ k ∧ k ≤ 48
  cols : (p.ls.length:Int)=56*(56-k)
  Y : V → P → Int
  yb : ∀ i x, Y i x=0 ∨ Y i x=1
  cap : ∀ i, S p.ls (Y i) ≤ 56-k
  linear : ∀ i j, i≠j → S p.ls (fun x => Y i x*Y j x) ≤ 1
  source : ∀ x, (∀ i, S u.ls (fun j => a.M (f i) (f j)*Y j x)=1) ∨
    ∃ r, a.Good r ∧ (∀ i, a.M r (f i)=0) ∧ ∀ i, Y i x=a.N (f i) r
namespace Patch
variable {a : Ambient W} (p : Patch W V P a)
theorem restrictSum (l : List V) (n : l.Nodup) (v : W → Int) (h : ∀ j, 0≤v j) :
    S l (fun j => v (p.f j)) ≤ S a.u.ls v := by
  induction l generalizing v with
  | nil =>
    change 0 ≤ _
    exact nn _ _ (fun j _ => h j)
  | cons i l ih =>
    obtain ⟨r,s⟩ := List.nodup_cons.mp n
    let w := fun j => v j-eqI (p.f i) j*v j
    have z := ih s w (by intro j;unfold w eqI;split <;> simp [h])
    have t : S l (fun j => w (p.f j))=S l (fun j => v (p.f j)) := by
      unfold S;apply congrArg List.sum;apply List.map_congr_left
      intro j b
      have d : p.f i ≠ p.f j := fun e => r ((p.inj i j e).symm ▸ b)
      simp [w,eqI,d]
    rw [t] at z;unfold w at z;rw [sub,delta] at z
    change v (p.f i)+S l (fun j => v (p.f j)) ≤ _
    omega
theorem cover (i : V) (x : P) :
    S p.u.ls (fun j => a.M (p.f i) (p.f j)*p.Y j x)=1 := by
  rcases p.source x with h|⟨r,e,b,c⟩
  · exact h i
  have h := p.restrictSum p.u.ls p.u.distinct (fun j => a.M (p.f i) j*a.N j r)
    (by intro j;rcases a.mb (p.f i) j with u|u <;> rcases a.nb j r with v|v <;> simp [u,v])
  have l := p.restrictSum p.u.ls p.u.distinct
    (fun j => a.M (p.f i) j-a.M (p.f i) j*a.N j r)
    (by intro j;rcases a.mb (p.f i) j with u|u <;> rcases a.nb j r with v|v <;> simp [u,v])
  rw [sub,sub,p.closed,a.md,a.newColumn r e _ (b i)] at l
  rw [a.newColumn r e _ (b i)] at h
  change S p.u.ls (fun j => a.M (p.f i) (p.f j)*a.N (p.f j) r) ≤ 1 at h
  simp only [c];omega
theorem col (x : P) : S p.u.ls (fun j => p.Y j x)=p.t := by
  have h := congrArg (S p.u.ls) (funext (fun i => p.cover i x))
  rw [swap,constant,p.size] at h
  have c : ∀ j, S p.u.ls (fun i => a.M (p.f i) (p.f j))=56 := by
    intro j;rw [← p.closed j];exact congrArg _ (funext fun i => a.ms (p.f i) (p.f j))
  simp only [right,c,scale] at h;omega
theorem exactDegree (i : V) : S p.p.ls (p.Y i)=56-p.k := by
  have h := extSum p.u (fun j => S p.p.ls (p.Y j)) (fun _ => 56-p.k) p.cap (by
    rw [swap];simp only [p.col,constant,p.size,p.cols]
    rw [Int.mul_assoc,Int.mul_assoc,Int.mul_comm p.t])
  exact congrFun h i
def toTest : Test V P where
  u := p.u
  p := p.p
  k := p.k
  t := p.t
  range := p.range
  size := p.size
  M i j := a.M (p.f i) (p.f j)
  Y := p.Y
  mb i j := a.mb (p.f i) (p.f j)
  yb := p.yb
  sym i j := a.ms (p.f i) (p.f j)
  diag i := a.refl (p.f i)
  weight := p.closed
  degree := p.exactDegree
  linear := p.linear
  cover := p.cover
theorem bounds (s : p.toTest.Split) (h : p.t ≤ p.k+1) :
    672 ≤ 48*(p.k+1) ∧ (p.t=2 → 1872 ≤ 48*(p.k+1)) := by
  have j : 13 ≤ p.k := p.toTest.globalBound s h
  refine ⟨by omega,?_⟩
  intro e
  have l : 38 ≤ p.k := p.toTest.threshold e s
  omega
end Patch
#print axioms Ambient.newColumn
#print axioms Patch.bounds

/- Seven disjoint rows plus one further row. No assumption on its hole. -/
namespace Ambient
variable (a : Ambient W)
def cut (x i : W) := S a.u.ls (fun j => a.M x j*a.N i j)
theorem cutLower (x i : W) (h : 8 ≤ S a.u.ls (fun j => a.N x j*a.M i j)) :
    8 ≤ a.cut x i := by
  have c := a.commute x i
  have q : prod a.u a.M a.N x i=a.cut x i := by
    apply congrArg (S a.u.ls);funext j;rw [a.ns j i]
  have r : prod a.u a.N a.M x i=S a.u.ls (fun j => a.N x j*a.M i j) := by
    apply congrArg (S a.u.ls);funext j;rw [a.ms j i]
  rw [q,r] at c;omega
theorem seven (x : W) (l : List W) (sz : l.length=7)
    (pack : ∀ j, S l (fun i => a.N i j) ≤ 1)
    (low : ∀ i ∈ l, 8 ≤ a.cut x i)
    (z : W) (cross : ∀ i ∈ l, S a.u.ls (fun j => a.N z j*a.N i j) ≤ 1) :
    a.cut x z ≤ 7 := by
  let v := fun j => S l (fun i => a.N i j)
  have lo := mono l (fun _ => 8) (a.cut x) low
  rw [constant,sz] at lo
  unfold cut at lo;rw [swap] at lo
  simp only [scale] at lo
  have cap : ∀ j, a.M x j*v j ≤ a.M x j := by
    intro j;have b : v j ≤ 1 := pack j
    rcases a.mb x j with e|e <;> simp [e,b]
  have eq := extSum a.u (fun j => a.M x j*v j) (a.M x) cap (by
    have h := mono a.u.ls _ _ (fun j _ => cap j)
    rw [a.md] at h ⊢
    change _ ≤ S a.u.ls (fun j => a.M x j*v j) at lo
    omega)
  have d := mono a.u.ls (fun j => a.M x j*a.N z j) (fun j => a.N z j*v j) (by
    intro j _
    have m : a.M x j*v j=a.M x j := congrFun eq j
    have n : 0≤v j := nn l (fun i => a.N i j) (by
      intro i _;change 0 ≤ a.N i j;have := a.nb i j;omega)
    rcases a.mb x j with b|b <;> rcases a.nb z j with c|c <;> simp [b,c] at m ⊢ <;> omega)
  have r := mono l (fun i => S a.u.ls (fun j => a.N z j*a.N i j)) (fun _ => 1) cross
  rw [constant,sz,swap] at r;simp only [scale] at r
  change _ ≤ S a.u.ls (fun j => a.N z j*S l (fun i => a.N i j)) at d
  unfold cut;omega
theorem excluded (x : W) (l : List W) (sz : l.length=7)
    (pack : ∀ j, S l (fun i => a.N i j) ≤ 1)
    (z : W) (cross : ∀ i ∈ l, S a.u.ls (fun j => a.N z j*a.N i j) ≤ 1)
    (inc : ∀ i ∈ z::l, 8 ≤ S a.u.ls (fun j => a.N x j*a.M i j)) : False := by
  have m := a.seven x l sz pack (fun i e => a.cutLower x i (inc i (List.mem_cons_of_mem _ e))) z cross
  have n := a.cutLower x z (inc z (by simp));omega
end Ambient
#print axioms Ambient.excluded
structure Diagnostic (V : Type) where
  u : Universe V
  Q : V → V → Int
  reg : ∀ i, S u.ls (Q i)=48
  sy : ∀ i j, Q i j=Q j i
  bits : ∀ i j, Q i j=0 ∨ Q i j=1
  diag : ∀ i, Q i i=1
  gap : ∀ i j, Q i ≠ Q j → S u.ls (fun k => Q i k*Q j k) ≤ 41
namespace Diagnostic
variable (g : Diagnostic V)
def overlap (i j : V) := S g.u.ls (fun k => g.Q i k*g.Q j k)
def active (i : V) := ∃ j, g.Q i j=1 ∧ g.Q i ≠ g.Q j
def cost (i : V) := S g.u.ls (fun j => g.Q i j*(48-g.overlap i j))
def dup (i j : V) := eqI (g.Q i) (g.Q j)
def edge (i j : V) := g.Q i j-g.dup i j
def deg (i : V) := S g.u.ls (g.edge i)
def score (i j : V) := (55-g.deg i)*g.edge i j
theorem bitsE (i j : V) : g.edge i j=0 ∨ (g.edge i j=1 ∧ g.Q i j=1 ∧ g.Q i≠g.Q j) := by
  by_cases e : g.Q i=g.Q j
  · simp [edge,dup,eqI,e,g.diag]
  rcases g.bits i j with h|h <;> simp [edge,dup,eqI,e,h]
theorem es (i j : V) : g.edge i j=g.edge j i := by
  unfold edge dup eqI;rw [g.sy i j,eq_comm (a:=g.Q i)]
theorem degEq (i : V) : g.deg i=48-S g.u.ls (g.dup i) := by
  unfold deg edge;rw [sub,g.reg]
theorem top (i : V) : g.deg i≤47 := by
  have h := term g.u.ls (g.dup i) (by intro j _;unfold dup eqI;split <;> decide) i (g.u.all i)
  have d : g.dup i i=1 := by simp [dup,eqI]
  rw [g.degEq];omega
theorem pair (i j : V) (e : g.Q i j=1) (n : g.Q i≠g.Q j) :
    55 ≤ g.deg i+g.deg j := by
  have h := mono g.u.ls (fun w => g.dup i w+g.dup j w) (fun w => g.Q i w*g.Q j w) (by
    intro w _
    by_cases a : g.Q i=g.Q w
    · have b : g.Q j≠g.Q w := fun t => n (a.trans t.symm)
      have r := congrFun a j
      rw [g.sy w j] at r
      simp [dup,eqI,a,b,g.diag,← r,e]
    by_cases b : g.Q j=g.Q w
    · have r := congrFun b i
      rw [g.sy w i,g.sy j i] at r
      simp [dup,eqI,a,b,g.diag,← r,e]
    rcases g.bits i w with l|l <;> rcases g.bits j w with p|p <;> simp [dup,eqI,a,b,l,p])
  rw [add] at h;rw [g.degEq,g.degEq];have := g.gap i j n;omega
theorem award (i : V) (a : g.active i) : 376 ≤ S g.u.ls (g.score i) := by
  obtain ⟨j,e,n⟩ := a
  have := g.pair i j e n
  have := g.top j
  have z := Int.mul_nonneg (show 0 ≤ g.deg i-8 by omega)
    (show 0 ≤ 47-g.deg i by have := g.top i;omega)
  unfold score;rw [scale]
  change 376 ≤ (55-g.deg i)*g.deg i
  simp only [Int.mul_sub,Int.sub_mul] at z ⊢;omega
theorem charge (a : ∀ i, g.active i) :
    (g.u.ls.length:Int)*752 ≤ 55*S g.u.ls g.deg := by
  have h := mono g.u.ls (fun _ => 376) (fun i => S g.u.ls (g.score i)) (fun i _ => g.award i (a i))
  rw [constant] at h
  have r := mono g.u.ls (fun i => S g.u.ls (fun j => g.score i j+g.score j i))
    (fun i => 55*g.deg i) (by
      intro i _
      change _ ≤ 55*S g.u.ls (g.edge i)
      rw [← scale];apply mono
      intro j _
      unfold score;rw [g.es j i]
      rcases g.bitsE i j with z|⟨z,e,n⟩
      · simp [z]
      · have := g.pair i j e n;rw [z];omega)
  simp only [add] at r
  rw [scale,swap g.u.ls g.u.ls (fun i j => g.score j i)] at r
  change S g.u.ls (fun i => S g.u.ls (g.score i)) + S g.u.ls (fun i => S g.u.ls (g.score i)) ≤ 55*S g.u.ls g.deg at r
  omega
def deficit := (g.u.ls.length:Int)*2304-S g.u.ls (fun i => prod g.u (prod g.u g.Q g.Q) g.Q i i)
theorem formula : S g.u.ls g.cost=g.deficit := by
  have e : g.cost = fun i => 2304-prod g.u (prod g.u g.Q g.Q) g.Q i i := by
    funext i; unfold cost
    simp only [Int.mul_sub,sub,right,g.reg]
    have r : (fun j => g.Q i j*g.overlap i j) =
        fun j => prod g.u g.Q g.Q i j*g.Q j i := by
      funext j
      have m : g.overlap i j=prod g.u g.Q g.Q i j := by
        unfold overlap prod;apply congrArg (S g.u.ls);funext k;rw [g.sy j k]
      rw [m,g.sy j i,Int.mul_comm]
    rw [r];rfl
  rw [e,sub,constant];rfl
theorem weighted (a : ∀ i, g.active i) (l : Int) (h : 0 ≤ l)
    (gap : ∀ i j, g.Q i≠g.Q j → g.overlap i j ≤ 48-l) :
    752*(l*(g.u.ls.length:Int)) ≤ 55*g.deficit := by
  have z := mono g.u.ls (fun i => l*g.deg i) g.cost (by
    intro i _
    change l*S g.u.ls (g.edge i) ≤ g.cost i
    rw [← scale];apply mono;intro j _
    change l*g.edge i j ≤ g.Q i j*(48-g.overlap i j)
    by_cases e : g.Q i=g.Q j
    · have r : g.overlap i j=48 := by
        unfold overlap;rw [e,← g.reg j]
        apply congrArg (S g.u.ls);funext k
        rcases g.bits j k with b|b <;> simp [b]
      simp [r,edge,dup,eqI,e,g.diag]
    · have := gap i j e
      rcases g.bits i j with b|b <;> simp [edge,dup,eqI,e,b] <;> omega)
  rw [scale,g.formula] at z
  have q := Int.mul_le_mul_of_nonneg_left (g.charge a) h
  rw [← Int.mul_assoc,Int.mul_comm _ 752,Int.mul_left_comm l 55] at q
  omega
theorem traceGap (a : ∀ i, g.active i) (k : Int) (r : 13 ≤ k ∧ k ≤ 48)
    (sz : (g.u.ls.length:Int)=48*(k+1))
    (gap : ∀ i j, g.Q i≠g.Q j → g.overlap i j ≤ k)
    (tri : ∃ z, g.deficit=6*z) : 192954 ≤ g.deficit := by
  obtain ⟨z,hz⟩ := tri
  by_cases c : k≤41
  · have w := g.weighted a (48-k) (by omega) (by
      intro i j e;have := gap i j e;omega)
    rw [sz,Int.mul_left_comm (48-k) 48] at w
    have t := Int.mul_nonneg (show 0≤k-6 by omega) (show 0≤41-k by omega)
    simp only [Int.mul_sub,Int.sub_mul,Int.mul_add] at t w;omega
  · have w := g.weighted a 7 (by decide) (fun i j e => g.gap i j e)
    rw [sz] at w;omega
end Diagnostic
#print axioms Diagnostic.traceGap
namespace Test
variable (g : Test V P)
theorem edgeBound (i : V) (l : g.k = 13) :
    3136+13*(g.t*(56-g.k)) ≤ 56*g.t*13 + 43*g.mult i + 559 := by
  have w := mono g.u.ls (fun j => g.dot i j+13*g.hits i j)
    (fun j => 13+43*g.same i j+559*eqI i j) (by
      intro j _
      by_cases h : i=j
      · subst j;simp only [(g.diagonal i).1,(g.diagonal i).2,eqI,same,if_true];have := g.range;omega
      have b : g.hits i j ≤ 1 := g.linear i j h
      by_cases q : 0<g.hits i j
      · have a := g.exclusive i j h q
        have z : g.dot i j=0 := by
          have r : (fun v => g.M i v*g.M j v)=(fun _ : V => (0:Int)) := by
            funext v;have := a v
            rcases g.mb i v with u|u <;> rcases g.mb j v with t|t <;> simp [u,t] <;> omega
          unfold dot;rw [r,constant,Int.mul_zero]
        simp only [z,eqI,if_neg h,same];split <;> omega
      by_cases e : g.M i=g.M j
      · have z : g.dot i j=56 := by unfold dot;rw [← e];exact (g.diagonal i).1
        simp only [z,eqI,if_neg h,same,if_pos e];omega
      · have := g.gap i j e
        simp only [eqI,if_neg h,same,if_neg e];omega)
  rw [add,scale,(g.total i).1,(g.total i).2,add,add,constant,g.size,scale,scale,deltaOne] at w
  unfold mult;omega
theorem minimum (i : V) (h : g.k=13) (t : g.t≤14) : 5 ≤ g.mult i := by
  have z := g.edgeBound i h;rw [h] at z;omega
theorem twinsFull (i j : V) (e : g.M i j=1) (n : g.M i≠g.M j)
    (h : g.k=13) (t : g.t≤14) (m : 8≤g.mult i) : g.mult i=8 ∧ g.mult j=5 := by
  have := g.minimum j h t;have := g.twins i j e n;omega
theorem noTriple (i j z : V) (e : g.M i j=1) (d : g.M i z=1) (b : g.M j z=1)
    (u : g.M i≠g.M j) (v : g.M i≠g.M z) (r : g.M j≠g.M z)
    (h : g.k=13) (t : g.t≤14) : False := by
  have p := mono g.u.ls (fun w => g.same i w+g.same j w+g.same z w)
    (fun w => g.M i w*g.M j w) (by
      intro w _
      have f : ∀ x y, g.M x y=1 → g.M y=g.M w → g.M x w=1 := by
        intro x y l a;rw [g.sym,a.symm,g.sym,l]
      by_cases a : g.M i=g.M w
      · have l := f i i (g.diag i) a
        have m := f j i ((g.sym j i).trans e) a
        have c : g.M j≠g.M w := fun s => u (a.trans s.symm)
        have q : g.M z≠g.M w := fun s => v (a.trans s.symm)
        simp [same,a,c,q,l,m]
      by_cases c : g.M j=g.M w
      · have l := f i j e c
        have m := f j j (g.diag j) c
        have q : g.M z≠g.M w := fun s => r (c.trans s.symm)
        simp [same,a,c,q,l,m]
      by_cases q : g.M z=g.M w
      · have l := f i z d q;have m := f j z b q;simp [same,a,c,q,l,m]
      rcases g.mb i w with a'|a' <;> rcases g.mb j w with b'|b' <;> simp [same,a,c,q,a',b'])
  rw [add,add] at p
  change g.mult i+g.mult j+g.mult z ≤ g.dot i j at p
  have := g.minimum i h t;have := g.minimum j h t;have := g.minimum z h t
  have := g.gap i j u;omega
/- If a row has at least eight twins, all of its other neighbours
   come in whole classes of size five. Count one representative each. -/
def chi (p : Prop) : Int := if p then 1 else 0
theorem fives (l : List V) (R : V → V → Prop) (w : V → Prop)
    (sy : ∀ x y, R x y → R y x)
    (tr : ∀ x y z, R x y → R y z → R x z)
    (closed : ∀ x y, w x → R x y → w y)
    (cnt : ∀ x, w x → S l (fun y => if R x y then (1:Int) else 0)=5) :
    ∃ n : Int, S l (fun y => chi (w y))=5*n := by
  suffices aux : ∀ m : Nat, ∀ u : V → Prop,
      (∀ x y, u x → R x y → u y) → (∀ x, u x → w x) →
      S l (fun y => chi (u y)) ≤ (m:Int) →
      ∃ n : Int, S l (fun y => chi (u y))=5*n by
    apply aux l.length w closed (fun _ a => a)
    have d := mono l (fun y => chi (w y)) (fun _ => 1)
      (by intro y _;by_cases e : w y <;> simp [chi,e])
    rw [constant] at d;omega
  intro m;induction m using Nat.strongRecOn with
  | ind m ih =>
    intro u cl incl size
    by_cases a : ∃ i, u i
    · obtain ⟨i,r⟩ := a
      let v := fun x => u x ∧ ¬R i x
      have eq : (fun y => chi (u y))=fun y =>
          (chi (v y))+(if R i y then (1:Int) else 0) := by
        funext y;by_cases e : R i y
        · simp [chi,v,e,cl i y r e]
        · simp [chi,v,e]
      have z := nn l (fun y => chi (v y))
        (by intro y _;by_cases e : v y <;> simp [chi,e])
      rw [eq,add,cnt i (incl i r)] at size ⊢
      obtain ⟨b,c⟩ := ih (m-1) (by omega) v (by
        intro x y q d
        exact ⟨cl x y q.1 d,fun e => q.2 (tr i y x e (sy x y d))⟩)
        (fun x e => incl x e.1) (by omega)
      exact ⟨b+1,by rw [c];omega⟩
    · have e : ∀ i, ¬u i := fun i r => a ⟨i,r⟩
      exact ⟨0,by simp [chi,e,constant]⟩
theorem impossibleEight (i : V) (m : 8≤g.mult i) (n : ∃ j, g.M i j=1 ∧ g.M i≠g.M j)
    (h : g.k=13) (t : g.t≤14) : False := by
  let w := fun j => g.M i j=1 ∧ g.M i≠g.M j
  obtain ⟨j,e,d⟩ := n
  have u := (g.twinsFull i j e d h t m).1
  obtain ⟨b,c⟩ := fives g.u.ls (fun x y => g.M x=g.M y) w
    (fun _ _ r => r.symm) (fun _ _ _ r s => r.trans s)
    (by
      intro x y r a
      change g.M x=g.M y at a
      exact ⟨by rw [g.sym,← a,g.sym];exact r.1,fun l => r.2 (l.trans a.symm)⟩)
    (fun x l => (g.twinsFull i x l.1 l.2 h t m).2)
  have q : (fun y => chi (w y)) = fun y => g.M i y-g.same i y := by
    funext y;by_cases l : g.M i=g.M y
    · simp [chi,w,same,l,g.diag]
    · rcases g.mb i y with z|z <;> simp [chi,w,same,z,l]
  rw [q,sub,g.weight] at c
  unfold mult at u;omega
theorem sharpen (s : g.Split) (t : g.t≤g.k+1)
    (i j z : V) (a : g.M i j=1) (b : g.M i z=1) (c : g.M j z=1)
    (varied : ∃ w, g.M i w=1 ∧ g.M i≠g.M w)
    (rigid : g.M i=g.M j ∨ g.M i=g.M z ∨ g.M j=g.M z → 8≤g.mult i) :
    720 ≤ 48*(g.k+1) := by
  have := g.globalBound s t
  by_cases h : g.k=13
  · have l : g.t≤14 := by omega
    exfalso
    apply g.impossibleEight i _ varied h l
    apply rigid
    by_cases u : g.M i=g.M j
    · exact Or.inl u
    by_cases v : g.M i=g.M z
    · exact Or.inr (Or.inl v)
    exact Or.inr (Or.inr (Classical.byContradiction fun r => g.noTriple i j z a b c u v r h l))
  · omega
end Test
#print axioms Test.sharpen
end
end Residue
