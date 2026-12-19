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
structure Probe (V P : Type) where
  u : Universe V
  p : Universe P
  X : V → P → Int
  Q : V → V → Int
  C : V → P → Int
  xb : ∀ i x, X i x=0 ∨ X i x=1
  qb : ∀ i j, Q i j=0 ∨ Q i j=1
  cb : ∀ i x, C i x=0 ∨ C i x=1
  weight : ∀ i, S p.ls (X i)=8
  contact : ∀ i, S p.ls (C i)=64
  linear : ∀ i j, i ≠ j → S p.ls (fun x => X i x * X j x) ≤ 1
  separate : ∀ i j, C i ≠ C j →
    S p.ls (fun x => C i x * C j x) ≤ 15
  identity : ∀ i x, S u.ls (fun j => Q i j * X j x) = 1 - C i x
namespace Probe
variable (g : Probe V P)
def loss (i j : V) (k : V) := g.Q i k * (1 - g.Q j k)
def dist (i j : V) := S g.u.ls (g.loss i j)
def dot (f h : P → Int) := S g.p.ls (fun x => f x*h x)
end Probe
structure Island (V P : Type) extends Probe V P where
  sy : ∀ i j, Q i j=Q j i
  mass : ∀ i, S u.ls (Q i)=48
  diag : ∀ i, Q i i=1
  meet : ∀ i j, C i ≠ C j → toProbe.dot (C i) (C j)=8 ∨ toProbe.dot (C i) (C j)=15
  cells : p.ls.length=448
namespace Island
variable (g : Island V P)
def n := (g.u.ls.length:Int)
def useAt (x : P) := S g.u.ls (fun i => g.X i x)
theorem balance (x : P) :
    S g.u.ls (fun i => g.C i x) = g.n-48*g.useAt x := by
  have a : ∀ i, g.C i x = 1-S g.u.ls (fun j => g.Q i j * g.X j x) := by
    intro i;rw [g.identity];omega
  have c : ∀ j, S g.u.ls (fun i => g.Q i j)=48 := by
    intro j
    have e : (fun i => g.Q i j)=g.Q j := funext (fun i => g.sy i j)
    rw [e,g.mass]
  simp only [a,sub,constant]
  rw [swap]
  simp only [right,c,scale,Int.mul_one,n,useAt]
theorem cap (x : P) : 48*g.useAt x ≤ g.n := by
  have h := nn g.u.ls (fun i => g.C i x) (by
    intro i _;change 0 ≤ g.C i x;have := g.cb i x;omega)
  rw [g.balance] at h;omega
theorem band (a : Int) (h : g.n < 48*(a+1)) : g.n ≤ 56*a := by
  have t := mono g.p.ls g.useAt (fun _ => a) (by
    intro x _;change g.useAt x ≤ a;have := g.cap x;omega)
  unfold useAt at t
  rw [swap,constant,g.cells] at t
  simp only [g.weight,constant] at t
  unfold n;omega
theorem only (h : g.n < 96) (x : P) (v : V) (a : g.X v x=1)
    (i : V) : g.C i x=1-g.Q i v := by
  have le : ∀ w, eqI v w ≤ g.X w x := by
    intro w;by_cases b : v=w
    · subst w;simp [eqI,a]
    · simp only [eqI,if_neg b];have := g.xb w x;omega
  have c := mono g.u.ls (eqI v) (fun w => g.X w x) (fun w _ => le w)
  rw [deltaOne] at c
  have e : eqI v=(fun w => g.X w x) := by
    apply extSum g.u _ _ le
    rw [deltaOne];have b := g.cap x;unfold useAt at b;omega
  have b := g.identity i x
  have d : (fun j => g.Q i j * g.X j x) = fun j => eqI v j*g.Q i j := by
    funext j; rw [e];exact Int.mul_comm _ _
  rw [d,delta] at b;omega
theorem localCount (h : g.n<96) (i v : V) :
    S g.p.ls (fun x => g.C i x*g.X v x)=(1-g.Q i v)*8 := by
  rw [← g.weight v,← scale]
  apply congrArg (S g.p.ls);funext x
  rcases g.xb v x with c|c
  · simp [c]
  · rw [g.only h x v c i]
theorem multiple (h : g.n<96) (i j : V) :
    ∃ k : Int, g.toProbe.dot (g.C i) (g.C j)=64-k*8 := by
  have w : g.C j = fun x => 1-S g.u.ls (fun v => g.Q j v*g.X v x) := by
    funext x;rw [g.identity];omega
  unfold Probe.dot
  rw [w]
  simp only [Int.mul_sub,Int.mul_one,sub,g.contact,← scale]
  rw [swap]
  refine ⟨S g.u.ls (fun v => g.Q j v*(1-g.Q i v)),?_⟩
  rw [← right]
  congr 1
  apply congrArg (S g.u.ls);funext v
  rw [Int.mul_assoc,← g.localCount h i v,← scale]
  apply congrArg (S g.p.ls);funext x;ac_rfl
end Island
namespace Island
variable (g : Island V P)
theorem doubleUse (h : g.n=96) :
    ∃ x i j, i ≠ j ∧ g.X i x=1 ∧ g.X j x=1 := by
  have l : ∃ x, 1 < g.useAt x := by
    apply Classical.byContradiction
    intro no
    have t := mono g.p.ls g.useAt (fun _ => 1)
      (fun x _ => Int.le_of_not_gt (fun e => no ⟨x,e⟩))
    unfold useAt at t
    rw [swap,constant,g.cells] at t
    simp only [g.weight,constant] at t
    unfold n at h;omega
  obtain ⟨x,k⟩ := l
  exact ⟨x,two g.u (fun i => g.X i x) (fun i => g.xb i x) k⟩

theorem coverPair (h : g.n=96) (x : P) (i j : V) (d : i ≠ j)
    (a : g.X i x=1) (b : g.X j x=1) :
    ∀ k, g.Q i k + g.Q j k = 1 := by
  have up : ∀ k, g.Q i k+g.Q j k ≤ 1 := by
    intro k
    have nb : ∀ v, 0 ≤ g.Q k v*g.X v x := by
      intro v
      rcases g.qb k v with r|r <;> rcases g.xb v x with s|s <;> simp [r,s]
    rw [g.sy i k,g.sy j k]
    by_cases e : g.Q k i=1 ∧ g.Q k j=1
    · have t := atLeastTwo g.u (fun v => g.Q k v*g.X v x) nb i j d
        (by simp [e.1,a]) (by simp [e.2,b])
      rw [g.identity] at t;have := g.cb k x;omega
    · have := g.qb k i;have := g.qb k j;omega
  have eq := extSum g.u (fun k => g.Q i k+g.Q j k) (fun _ => 1) up (by
    rw [add,g.mass,g.mass,constant]; unfold n at h;omega)
  exact fun k => congrFun eq k

theorem twoTypes (h : g.n=96) (x : P) (i j : V) (d : i ≠ j)
    (a : g.X i x=1) (b : g.X j x=1) :
    ∀ k, g.C k=g.C i ∨ g.C k=g.C j := by
  have e := g.coverPair h x i j d a b
  have t : ∀ y, g.C i y+g.C j y=2-g.useAt y := by
    intro y
    have r : (fun v => (g.Q i v+g.Q j v)*g.X v y) = fun v => g.X v y := by
      funext v;rw [e,Int.one_mul]
    have s := congrArg (S g.u.ls) r
    simp only [Int.add_mul,add,g.identity] at s
    unfold useAt;omega
  intro k
  apply Classical.byContradiction
  intro neg
  have l := g.separate k i (fun u => neg (Or.inl u))
  have r := g.separate k j (fun u => neg (Or.inr u))
  have u := mono g.p.ls (g.C k)
    (fun y => g.C k y*g.C i y+g.C k y*g.C j y) (by
      intro y _
      have low := term g.u.ls (fun v => g.C v y)
        (by intro v _;change 0≤g.C v y;have := g.cb v y;omega) k (g.u.all k)
      rw [g.balance,h] at low
      change g.C k y ≤ _ at low
      have z := t y
      change g.C k y ≤ g.C k y*g.C i y+g.C k y*g.C j y
      rcases g.cb k y with w|w <;> simp only [w,Int.zero_mul,Int.one_mul] <;> omega)
  rw [g.contact,add] at u
  omega
theorem exactTypes (h : g.n=96)
    (cap : ∀ i, S g.u.ls (fun j => eqI (g.C i) (g.C j)) ≤ 48) :
    ∃ i j, g.C i ≠ g.C j ∧ (∀ k, g.C k=g.C i ∨ g.C k=g.C j) ∧
    S g.u.ls (fun k => eqI (g.C i) (g.C k))=48 ∧
    S g.u.ls (fun k => eqI (g.C j) (g.C k))=48 ∧
    (∀ k, g.Q i k+g.Q j k=1) := by
  obtain ⟨x,i,j,d,a,b⟩ := g.doubleUse h
  have r := g.twoTypes h x i j d a b
  have l := cap i
  have v := cap j
  unfold n at h
  have ne : g.C i ≠ g.C j := by
    intro p
    have e : (fun k => eqI (g.C i) (g.C k))=fun _ => 1 := by
      funext k
      have f : g.C k=g.C i := (r k).elim id (fun q => q.trans p.symm)
      simp [eqI,f]
    rw [e,constant] at l;omega
  have sum : (fun k => eqI (g.C i) (g.C k)+eqI (g.C j) (g.C k))=fun _ => 1 := by
    funext k; rcases r k with t|t <;> simp [eqI,t,ne,Ne.symm ne]
  have c := congrArg (S g.u.ls) sum
  rw [add,constant] at c
  exact ⟨i,j,ne,r,by omega,by omega,g.coverPair h x i j d a b⟩
end Island
#print axioms Island.exactTypes
namespace Island
variable (g : Island V P)
theorem single (x : P) (i : V) (u : g.useAt x=1) (a : g.X i x=1) :
    ∀ k, g.Q i k = 1-g.C k x := by
  have e : eqI i = fun j => g.X j x := by
    apply extSum g.u
    · intro j
      by_cases t : i=j
      · subst j;simp [eqI,a]
      · simp only [eqI,if_neg t];have := g.xb j x;omega
    · rw [deltaOne];exact u.symm
  intro k
  have f := g.identity k x
  have b : (fun j => g.Q k j*g.X j x) = fun j => eqI i j*g.Q k j := by
    funext j;rw [e];exact Int.mul_comm _ _
  rw [b,delta] at f
  rw [g.sy i k];exact f
def opposite (i j : V) := ∀ k, g.Q i k+g.Q j k=1
theorem cohort (h : g.n=96) (i : V)
    (d : ∀ x, g.X i x=1 → ∃ j, i ≠ j ∧ g.X j x=1) :
    8 ≤ S g.u.ls (fun j => if g.opposite i j then 1 else 0) := by
  let f := fun j x => if i=j then 0 else g.X i x*g.X j x
  have upper : ∀ j, S g.p.ls (f j) ≤ if g.opposite i j then 1 else 0 := by
    intro j
    by_cases e : i=j
    · simp [f,e,constant];split <;> omega
    · by_cases t : g.opposite i j
      · simp only [f,if_neg e,if_pos t];exact g.linear _ _ e
      · have z : f j=fun _ => 0 := by
          funext x
          rcases g.xb i x with a|a
          · simp [f,a]
          rcases g.xb j x with b|b
          · simp [f,b]
          exact False.elim (t (g.coverPair h x i j e a b))
        rw [z,constant,if_neg t];omega
  have lo := mono g.p.ls (g.X i) (fun x => S g.u.ls (fun j => f j x)) (by
    intro x _
    have pos : ∀ j ∈ g.u.ls, 0≤f j x := by
      intro j _
      unfold f;split
      · omega
      · rcases g.xb i x with a|a <;> rcases g.xb j x with b|b <;> simp [a,b]
    rcases g.xb i x with a|a
    · rw [a];exact nn _ _ pos
    obtain ⟨j,t,b⟩ := d x a
    have y := term g.u.ls (fun j => f j x) pos j (g.u.all j)
    change f j x ≤ _ at y
    have eq : f j x=1 := by simp [f,t,a,b]
    rw [a];rw [eq] at y;exact y)
  rw [g.weight,swap] at lo
  exact Int.le_trans lo (mono _ _ _ (fun j _ => upper j))
end Island
#print axioms Island.cohort
