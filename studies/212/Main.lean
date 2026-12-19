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
variable {P : Type}
structure Model (V P : Type) where
  u : Universe V
  p : Universe P
  A : V → V → Int
  Q : V → V → Int
  B : P → V → Int
  H : P → V → Int
  d : V → Int
  sym : ∀ i j, A i j = A j i
  qs : ∀ i j, Q i j = Q j i
  deg : ∀ i, S u.ls (A i) = d i
  wt : ∀ i, S p.ls (fun a => B a i) = 8
  star : ∀ a i, S u.ls (fun j => B a j * A i j) = 1 - B a i - H a i
  path : ∀ i j, prod u A A i j + A i j = 56*eqI i j + 1 -
    S p.ls (fun a => B a i*B a j) - Q i j
namespace Model
variable (m : Model V P)
def overlap (i j : V) := S m.p.ls (fun a => m.B a i*m.H a j)
def gram (i j : V) := S m.p.ls (fun a => m.B a i*m.B a j)
def reach (i j : V) := S m.u.ls (fun k => m.Q i k*m.A j k)
theorem gs (i j : V) : m.gram i j = m.gram j i := by
  unfold gram; simp only [Int.mul_comm]
theorem ga (i j : V) :
    S m.u.ls (fun k => m.gram i k*m.A j k) =
    8 - m.gram i j - m.overlap i j := by
  unfold gram overlap
  simp only [← right, Int.mul_assoc]
  rw [swap]
  simp only [scale,m.star,Int.mul_sub,Int.mul_one,sub,m.wt]
theorem cubic (i j : V) :
    prod m.u (prod m.u m.A m.A) m.A i j + prod m.u m.A m.A i j =
    56*m.A j i + m.d j - (8-m.gram i j-m.overlap i j) - m.reach i j := by
  have a := congrArg (fun f : V → Int => S m.u.ls (fun k => f k*m.A j k))
    (funext (m.path i))
  dsimp only at a
  simp only [Int.add_mul,Int.sub_mul,Int.mul_assoc,Int.one_mul,add,sub,scale,delta,m.deg] at a
  have b := m.ga i j
  unfold gram at b
  rw [b] at a
  have e : ∀ k, m.A k j = m.A j k := fun k => m.sym k j
  unfold prod reach at *
  simp only [e]
  exact a
theorem reciprocity (i j : V) :
    m.reach j i + m.overlap i j + m.d j =
    m.reach i j + m.overlap j i + m.d i := by
  have a := m.cubic i j
  have b := m.cubic j i
  have tr : ∀ x y, prod m.u m.A m.A x y = prod m.u m.A m.A y x := by
    intro x y
    unfold prod
    apply congrArg (S m.u.ls)
    funext k; rw [m.sym k y,m.sym k x,Int.mul_comm]
  have c : prod m.u (prod m.u m.A m.A) m.A i j =
      prod m.u (prod m.u m.A m.A) m.A j i := by
    rw [assoc]
    unfold prod
    apply congrArg (S m.u.ls)
    funext k
    change m.A i k * prod m.u m.A m.A k j = prod m.u m.A m.A j k * m.A k i
    rw [tr k j, m.sym i k, Int.mul_comm]
  rw [c,tr i j,m.gs i j,m.sym j i] at a
  omega
end Model
namespace Model
variable (m : Model V P)
def val (a : P) := S m.u.ls (m.B a)
def loadH (a : P) := S m.u.ls (m.H a)
theorem census (a : P) :
    m.loadH a + m.val a + S m.u.ls (fun i => m.B a i*m.d i) =
    (m.u.ls.length:Int) := by
  have e := congrArg (S m.u.ls) (funext (m.star a))
  rw [swap,sub,sub,constant] at e
  have t : ∀ i, S m.u.ls (fun j => m.B a i*m.A j i) = m.B a i*m.d i := by
    intro i
    rw [scale,← m.deg]
    exact congrArg (fun n => m.B a i*n)
      (congrArg (S m.u.ls) (funext (fun j => m.sym j i)))
  simp only [t] at e
  unfold loadH val
  omega

theorem pathMass (i : V) (points : ∀ p, m.val p=56) :
    S m.u.ls (m.Q i) + m.d i + S m.u.ls (fun j => m.A i j*m.d j)
      = (m.u.ls.length:Int) - 392 := by
  have e := congrArg (S m.u.ls) (funext (m.path i))
  have a : S m.u.ls (prod m.u m.A m.A i) =
      S m.u.ls (fun j => m.A i j * m.d j) := by
    unfold prod
    rw [swap];simp only [scale,m.deg]
  have b : S m.u.ls (fun j => S m.p.ls (fun p => m.B p i*m.B p j)) = 448 := by
    rw [swap]
    unfold val at points
    simp only [scale,points]
    rw [right,m.wt];decide
  have c := delta m.u i (fun _ => 1)
  simp only [Int.mul_one] at c
  rw [add,sub,sub,add,scale,c,constant,b,a,m.deg] at e
  omega
end Model

structure Census (V P : Type) extends Model V P where
  size : u.ls.length=2800
  pc : p.ls.length=400
  root : P → Prop
  nonneg : ∀ a i, 0 ≤ H a i
  pencils : ∀ a, S u.ls (fun i => B a i * (d i - 48)) =
    if root a then 56 else 8
  flag : V → Int
  fdegree : ∀ i, d i = 48+flag i
  rootSum : ∀ i, S p.ls (fun a => (if root a then (1:Int) else 0)*B a i)=flag i
namespace Census
variable (g : Census V P)
theorem holes (a : P) :
    g.loadH a + 49*g.val a = if g.root a then 2744 else 2792 := by
  have e := g.census a
  have b := g.pencils a
  simp only [Int.mul_sub,sub,right] at b
  rw [g.size] at e
  unfold Model.val at *
  by_cases r : g.root a <;> simp [r] at b ⊢ <;> omega
theorem regular (a : P) : g.val a=56 := by
  have upper : ∀ i, g.val i ≤ 56 := by
    intro i
    have h := g.holes i
    have n : 0 ≤ g.loadH i := nn _ _ (fun j _ => g.nonneg i j)
    split at h <;> omega
  have all : S g.p.ls g.toModel.val = 22400 := by
    unfold Model.val
    rw [swap]
    simp only [g.wt,constant,g.size]; decide
  have e := term g.p.ls (fun i => 56-g.val i)
    (by intro i _; change 0 ≤ 56-g.val i;have := upper i;omega) a (g.p.all a)
  rw [sub,constant,all,g.pc] at e
  change 56-g.val a ≤ _ at e
  have := upper a
  omega
theorem loads (a : P) : g.loadH a = if g.root a then 0 else 48 := by
  have h := g.holes a
  rw [g.regular] at h
  by_cases r : g.root a <;> simp [r] at h ⊢ <;> omega
theorem noRootHole (a : P) (i : V) (r : g.root a) : g.H a i=0 := by
  have e := term g.u.ls (g.H a) (fun j _ => g.nonneg a j) i (g.u.all i)
  change g.H a i ≤ g.loadH a at e
  rw [g.loads,if_pos r] at e
  have := g.nonneg a i
  omega
theorem forced (i : V)
    (roots : S g.p.ls (fun a => if g.root a then (1:Int) else 0)=8) :
    S g.u.ls (fun j => g.A i j*g.flag j) = 8-g.flag i ∧
    S g.u.ls (g.Q i)=48-48*g.flag i := by
  let r : P → Int := fun a => if g.root a then 1 else 0
  have b : S g.p.ls (fun a => r a*g.H a i)=0 := by
    have h : (fun a => r a*g.H a i) = fun _ => 0 := by
      funext a
      by_cases t : g.root a
      · simp [r,t,g.noRootHole a i t]
      · simp [r,t]
    rw [h,constant];omega
  have k : S g.u.ls (fun j => g.A i j*g.flag j)=8-g.flag i := by
    have e := funext (fun j => g.rootSum j)
    change (fun j => S g.p.ls (fun a => r a*g.B a j)) = g.flag at e
    have h : S g.u.ls (fun j => g.flag j*g.A i j) =
        S g.p.ls (fun a => r a*(1-g.B a i-g.H a i)) := by
      rw [← e]
      simp only [← right,Int.mul_assoc]
      rw [swap]; simp only [scale,g.star]
    have d := g.rootSum i
    change S g.p.ls (fun a => r a*g.B a i)=g.flag i at d
    change S g.p.ls r=8 at roots
    simp only [Int.mul_sub,Int.mul_one,sub,roots,b,d,Int.sub_zero] at h
    simpa only [Int.mul_comm] using h
  refine ⟨k,?_⟩
  have p := g.pathMass i g.regular
  have d : S g.u.ls (fun j => g.A i j*g.d j) =
      g.d i*48 + (8-g.flag i) := by
    calc
      _ = S g.u.ls (fun j => g.A i j*48 + g.A i j*g.flag j) := by
        apply congrArg (S g.u.ls);funext j; rw [g.fdegree,Int.mul_add]
      _ = _ := by rw [add,right,k,g.deg]
  rw [g.size,d,g.fdegree] at p
  omega
end Census
#print axioms Census.regular
#print axioms Census.loads
#print axioms Census.forced
