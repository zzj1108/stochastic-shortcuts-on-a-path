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
theorem moment (h : g.n<96) (i : V) :
    S g.u.ls (fun j => g.toProbe.dot (g.C i) (g.C j)) = 18432-320*g.n := by
  have a : S g.p.ls (fun x => g.C i x*g.useAt x)=8*g.n-384 := by
    unfold useAt
    simp only [← scale]
    rw [swap]
    simp only [g.localCount h i,right,sub,constant,g.mass,n]
    omega
  unfold Probe.dot
  rw [swap]
  simp only [scale,g.balance,Int.mul_sub,sub]
  have e : (fun x => g.C i x*(48*g.useAt x)) = fun x => 48*(g.C i x*g.useAt x) := by
    funext x;ac_rfl
  rw [e,right,g.contact,scale,a]
  omega

theorem evenSize (l : List V) :
    ∃ k : Int, S l (fun i => S l (g.Q i)) = (l.length:Int)+2*k := by
  induction l with
  | nil => exact ⟨0,by simp [S]⟩
  | cons a l ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨k+S l (g.Q a),?_⟩
    change (g.Q a a+S l (g.Q a))+S l (fun i => g.Q i a+S l (g.Q i))=_
    have r : (fun i => g.Q i a) = g.Q a := funext (fun i => g.sy _ _)
    rw [add,h,r,g.diag,List.length_cons];omega

theorem dichotomy (i : V) (h : g.n<96) : g.n=48 ∧ ∀ x y, g.Q x y=1 := by
  have e := g.moment h i
  let f := fun j => eqI (g.C i) (g.C j)
  have a : (fun j => g.toProbe.dot (g.C i) (g.C j)) = fun j => 8+56*f j := by
    funext j
    by_cases t : g.C i=g.C j
    · have b : g.toProbe.dot (g.C i) (g.C j)=64 := by
        unfold Probe.dot;rw [t,← g.contact j]
        apply congrArg (S g.p.ls); funext x
        rcases g.cb j x with u|u <;> simp [u]
      rw [b]; simp [f,eqI,t]
    · have b := g.meet i j t
      obtain ⟨k,u⟩ := g.multiple h i j
      simp only [f,eqI,if_neg t]
      omega
  rw [a,add,constant,scale] at e
  have b := g.band 1 (by omega)
  obtain ⟨k,p⟩ := g.evenSize g.u.ls
  simp only [g.mass,constant] at p
  have low : 48 ≤ g.n := by
    have u := mono g.u.ls (g.Q i) (fun _ => 1) (by
      intro j _;change g.Q i j ≤ 1; have := g.qb i j;omega)
    rw [g.mass,constant] at u;unfold n;omega
  unfold n at *
  have r : (g.u.ls.length:Int) = 48 := by
    have opts : (g.u.ls.length:Int)=48 ∨ (g.u.ls.length:Int)=50 ∨ (g.u.ls.length:Int)=52 ∨ (g.u.ls.length:Int)=54 ∨ (g.u.ls.length:Int)=56 := by
      clear e; omega
    rcases opts with z|z|z|z|z <;> rw [z] at e ⊢ <;> omega
  refine ⟨r,?_⟩
  intro x y
  have t : g.Q x = fun _ => 1 := by
    apply extSum g.u
    · intro j;change g.Q x j ≤ 1;have := g.qb x j;omega
    · rw [g.mass,constant,r];decide
  rw [t]
end Island
#print axioms Island.band
#print axioms Island.dichotomy
