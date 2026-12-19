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

variable {P L D : Type}
structure Planes (P L D : Type) where
  pts : Universe P
  q : Int
  order : 2≤q
  line : L → P → Int
  plane : D → P → Int
  lb : ∀ l x, line l x=0 ∨ line l x=1
  pb : ∀ d x, plane d x=0 ∨ plane d x=1
  size : ∀ l, S pts.ls (line l)=q+1
  through : ∀ i j, i ≠ j → ∃ d, plane d i=1 ∧ plane d j=1
  join : ∀ x y : P, x ≠ y → ∃ l, ∀ z, (∀ d, plane d x=1 → plane d y=1 →
      plane d z=1) → line l z=1
  sectionSize : ∀ l d, ∃ k : Int, S pts.ls (fun x => line l x * plane d x) = 1+q*k
  unique : ∀ a b, line a=line b → a=b
namespace Planes
variable (p : Planes P L D)
def word (f : P → Int) :=
  (∀ x, f x=0 ∨ f x=1) ∧ ∀ d, ∃ k : Int,
    S p.pts.ls (fun x => f x * p.plane d x) = 1+p.q*k
theorem classify (f : P → Int) (w : p.word f) (small : S p.pts.ls f ≤ p.q+1)
    (large : 1<S p.pts.ls f) : ∃ l, f=p.line l ∧ ∀ m, f=p.line m → m=l := by
  obtain ⟨i,j,ne,a,b⟩ := two p.pts f w.1 large
  have eqWeight : S p.pts.ls f = p.q+1 := by
    obtain ⟨d,u,v⟩ := p.through i j ne
    let g := fun x => f x * p.plane d x
    have bits : ∀ x, (g x=0 ∨ g x=1) ∧ g x≤f x := by
      intro x
      unfold g
      rcases w.1 x with hx|hx <;> rcases p.pb d x with k|k <;> simp [hx,k]
    have high := atLeastTwo p.pts g (by intro x;have := (bits x).1;omega)
      i j ne (by simp [g,u,a]) (by simp [g,v,b])
    obtain ⟨k,e⟩ := w.2 d
    change S p.pts.ls g = _ at e
    have kp : 1≤k := by
      apply Classical.byContradiction
      intro hk
      have h := Int.mul_le_mul_of_nonneg_left (show k≤0 by omega)
        (show 0≤p.q by have := p.order; omega)
      omega
    have vv := Int.mul_le_mul_of_nonneg_left kp (show 0≤p.q by have := p.order; omega)
    have lt := mono p.pts.ls g f (fun x _ => (bits x).2)
    omega
  obtain ⟨l,t⟩ := p.join i j ne
  have le : ∀ z, f z≤p.line l z := by
    intro z
    rcases w.1 z with hz|hz
    · have := p.lb l z; omega
    have c : p.line l z=1 := by
      apply t
      intro d u v
      let g := fun x => f x * p.plane d x
      have bits : ∀ x, (g x=0 ∨ g x=1) ∧ g x≤f x := by
        intro x
        unfold g
        rcases w.1 x with hx|hx <;> rcases p.pb d x with k|k <;> simp [hx,k]
      have high := atLeastTwo p.pts g (by intro x;have := (bits x).1;omega)
        i j ne (by simp [g,u,a]) (by simp [g,v,b])
      obtain ⟨k,e⟩ := w.2 d
      change S p.pts.ls g = _ at e
      have kp : 1≤k := by
        apply Classical.byContradiction
        intro hk
        have h := Int.mul_le_mul_of_nonneg_left (show k≤0 by omega)
          (show 0≤p.q by have := p.order; omega)
        omega
      have vv := Int.mul_le_mul_of_nonneg_left kp (show 0≤p.q by have := p.order; omega)
      have lt := mono p.pts.ls g f (fun x _ => (bits x).2)
      have eq := extSum p.pts g f (fun x => (bits x).2) (by omega)
      have lz := congrFun eq z
      simpa [g,hz] using lz
    omega
  have h := mono p.pts.ls f (p.line l) (fun x _ => le x)
  have t1 := p.size l
  have e := extSum p.pts f (p.line l) le (by omega)
  exact ⟨l,e,fun m a => p.unique _ _ (a.symm.trans e)⟩
end Planes
namespace Planes
variable (p : Planes P L D)
theorem remainder (l : List L) (holes : P → Int)
    (binary : ∀ a, holes a=0 ∨ holes a=1)
    (cover : ∀ a, holes a = 1 - S l (fun i => p.line i a))
    (planeCount : ∀ d, S p.pts.ls (p.plane d) = (l.length:Int)+1+p.q) :
    p.word holes := by
  refine ⟨binary,?_⟩
  intro d
  have aux : ∀ j : List L, ∃ k : Int,
      S j (fun i => S p.pts.ls (fun a => p.line i a*p.plane d a)) =
      (j.length:Int)+p.q*k := by
    intro j
    induction j with
    | nil => exact ⟨0,by simp [S]⟩
    | cons i j ih =>
      obtain ⟨k,h⟩ := ih
      obtain ⟨r,e⟩ := p.sectionSize i d
      refine ⟨r+k,?_⟩
      change S p.pts.ls (fun a => p.line i a*p.plane d a) +
        S j (fun x => S p.pts.ls (fun a => p.line x a*p.plane d a)) = _
      rw [h,e,Int.mul_add,List.length_cons]; omega
  obtain ⟨k,h⟩ := aux l
  refine ⟨1-k,?_⟩
  simp only [cover,Int.sub_mul,Int.one_mul,sub,← right]
  rw [swap p.pts.ls l, h,planeCount, Int.mul_sub]
  omega
end Planes
variable {L : Type}
structure Frame (V P L : Type) extends Model V P where
  Z : V → Prop
  lab : V → L
  h : V → L
  R : L → Prop
  inc : P → L → Int
  inj : ∀ x y, lab x = lab y → x=y
  partition : ∀ z, Z z → R (h z) ∨ ∃ w, Z w ∧ lab w=h z
  identify : ∀ x z, Z z → toModel.overlap x z =
    S p.ls (fun a => inc a (lab x)*inc a (h z))
  separate : ∀ z w, Z z → Z w →
    (∀ x, ¬Z x → toModel.overlap x z = toModel.overlap x w) → h z=h w
  degreeZ : ∀ z, Z z → d z=48
  degreeF : ∀ x, ¬Z x → d x=49
  noHole : ∀ x, ¬Z x → ∀ i, toModel.overlap i x=0
  noQ : ∀ x, ¬Z x → ∀ j, Q x j=0
  simple : ∀ x z, A x z=0 ∨ A x z=1
  exclude : ∀ x z w, A x z=1 → A x w=1 → Q z w=1 → z=w
  pos : ∀ i j, 0 ≤ toModel.reach i j
  full : ∀ l, S p.ls (fun a => inc a l * inc a l)=8
  thin : ∀ a b, a ≠ b → S p.ls (fun i => inc i a*inc i b) ≤ 1
  pair : ∀ z, Z z → ∃ t, Z t ∧ t ≠ z ∧ Q z t=1
  binary : ∀ i j, Q i j=0 ∨ Q i j=1
  hits : ∀ a, (∃ r, R r ∧ inc a r=1) →
    S u.ls (fun z => H a z)=48
  holeInc : ∀ a z, Z z → H a z=inc a (h z)
  noInc : ∀ a z, ¬Z z → H a z=0
  locus : ∀ r, R r → ∃ a, inc a r=1
  single : ∀ a r s, R r → R s → inc a r=1 → (inc a s=1 ↔ s=r)
  incBit : ∀ a l, inc a l=0 ∨ inc a l=1
  mass : ∀ z, Z z → S u.ls (Q z)=48
namespace Frame
variable (g : Frame V P L)
def Trans := ∀ i j k, g.Q i j=1 → g.Q j k=1 → g.Q i k=1
theorem rows (t : g.Trans) {z w : V} (e : g.Q z w=1) : g.Q z=g.Q w := by
  funext k
  have a := t z w k e
  have b := t w z k (by rw [g.qs]; exact e)
  have := g.binary z k
  have := g.binary w k
  omega
theorem boundary (x z : V) (a : ¬g.Z x) (b : g.Z z) :
    g.reach z x + g.overlap x z = 1 := by
  have h := g.reciprocity x z
  have e : g.reach x z = 0 := by
    unfold Model.reach
    simp only [g.noQ x a,Int.zero_mul,constant,Int.mul_zero]
  rw [g.degreeF x a,g.degreeZ z b,g.noHole x a,e] at h
  omega
theorem shared (t : g.Trans) (z w : V) (a : g.Z z) (b : g.Z w)
    (e : g.Q z w=1) : g.h z=g.h w := by
  apply g.separate z w a b
  intro x hx
  have c := g.boundary x z hx a
  have d := g.boundary x w hx b
  unfold Model.reach at c d
  rw [g.rows t e] at c
  omega
theorem near (t : g.Trans) (x z : V) : g.reach z x ≤ 1 := by
  by_cases h : ∃ i, g.Q z i=1 ∧ g.A x i=1
  · obtain ⟨i,a,b⟩ := h
    have f : (fun k => g.Q z k*g.A x k) = fun k => eqI i k * (1:Int) := by
      funext k
      by_cases e : i=k
      · subst k; simp [a,b,eqI]
      · have n : g.Q z k=1 → g.A x k=1 → False := by
          intro r s
          exact e (g.exclude x i k b s (t i z k (by rw [g.qs];exact a) r))
        have := g.binary z k
        have := g.simple x k
        simp only [eqI,if_neg e,Int.zero_mul]
        rcases g.binary z k with u|u
        · simp [u]
        · have l : g.A x k=0 := (g.simple x k).resolve_right (n u)
          simp [l]
    unfold Model.reach
    rw [f,delta]
    exact Int.le_refl _
  · have f : (fun k => g.Q z k*g.A x k) = fun _ => 0 := by
      funext k
      rcases g.binary z k with a|a
      · simp [a]
      · have n : g.A x k ≠ 1 := fun b => h ⟨k,a,b⟩
        have := g.simple x k
        have e : g.A x k=0 := by omega
        simp [e]
    unfold Model.reach
    rw [f,constant];omega
theorem reverseHit (t : g.Trans) (x z : V) (a : g.Z x) (b : g.Z z)
    (e : g.lab x=g.h z) : g.lab z=g.h x := by
  apply Classical.byContradiction
  intro h
  have c := g.reciprocity x z
  rw [g.degreeZ x a,g.degreeZ z b,g.identify x z b,g.identify z x a,e,g.full] at c
  have := g.near t z x
  have := g.pos z x
  have := g.thin _ _ h
  omega
theorem absent (t : g.Trans) (z : V) (a : g.Z z) : g.R (g.h z) := by
  rcases g.partition z a with e|⟨x,b,e⟩
  · exact e
  obtain ⟨w,c,n,q⟩ := g.pair z a
  have s := g.shared t z w a c q
  exact False.elim (n (g.inj w z ((g.reverseHit t x w b c (e.trans s)).trans
    (g.reverseHit t x z b a e).symm)))
theorem sat (u : Universe V) (f k : V → Int) (le : ∀ i, f i ≤ k i)
    (eq : S u.ls f = S u.ls k) : f=k := by
  funext i
  have t := term u.ls (fun x => k x-f x)
    (by intro x _; change 0 ≤ k x - f x; have := le x; omega) i (u.all i)
  rw [sub] at t; dsimp only at t
  have := le i
  omega
theorem fiber (t : g.Trans) (z : V) (a : g.Z z) :
    ∀ w, g.Q z w=1 ↔ g.Z w ∧ g.h z=g.h w := by
  have r := g.absent t z a
  obtain ⟨i,b⟩ := g.locus _ r
  have eq : g.Q z=g.H i := by
    apply sat g.u
    · intro w
      by_cases c : g.Z w
      · rw [g.holeInc i w c]
        rcases g.binary z w with q|q
        · have := g.incBit i (g.h w); omega
        · rw [q,← g.shared t z w a c q,b]
          exact Int.le_refl _
      · rw [g.qs,g.noQ w c,g.noInc i w c]
        exact Int.le_refl _
    · rw [g.mass z a,g.hits i ⟨_,r,b⟩]
  intro w
  by_cases c : g.Z w
  · rw [eq,g.holeInc i w c,g.single i _ _ r (g.absent t w c) b]
    simp [c,eq_comm]
  · simp [eq,g.noInc i w c,c]
theorem onto (t : g.Trans) (r : L) (hr : g.R r) :
    ∃ z, g.Z z ∧ g.h z=r := by
  obtain ⟨i,b⟩ := g.locus _ hr
  apply Classical.byContradiction
  intro n
  have f : g.H i = fun _ => 0 := by
    funext z
    by_cases a : g.Z z
    · rw [g.holeInc i z a]
      rcases g.incBit i (g.h z) with e|e
      · exact e
      · exact False.elim (n ⟨z,a,(g.single i _ _ hr (g.absent t z a) b).mp e⟩)
    · exact g.noInc i z a
  have c := g.hits i ⟨r,hr,b⟩
  rw [f,constant] at c
  omega
def Completion (parent : V → L) : Prop :=
  (∀ z, g.Z z → g.R (parent z) ∧ ∀ a, g.inc a (parent z)=g.H a z) ∧
  (∀ r, g.R r → ∃ z, g.Z z ∧ parent z=r) ∧
  (∀ z, g.Z z → ∀ w, g.Q z w=1 ↔ g.Z w ∧ parent z=parent w)
theorem criterion : g.Trans ↔ ∃ p, g.Completion p := by
  constructor
  · intro t
    exact ⟨g.h,fun z a => ⟨g.absent t z a,fun i => (g.holeInc i z a).symm⟩,
      g.onto t,g.fiber t⟩
  · rintro ⟨p,_,_,f⟩ i j k e b
    have a : g.Z i := by
      apply Classical.byContradiction
      intro h
      rw [g.noQ i h] at e
      contradiction
    obtain ⟨c,d⟩ := (f i a j).mp e
    obtain ⟨l,r⟩ := (f j c k).mp b
    exact (f i a k).mpr ⟨l,d.trans r⟩
theorem unique (p q : V → L) (a : g.Completion p) (b : g.Completion q)
    (z : V) (e : g.Z z) : p z=q z := by
  obtain ⟨r,h⟩ := a.1 z e
  obtain ⟨s,k⟩ := b.1 z e
  obtain ⟨i,l⟩ := g.locus _ s
  exact (g.single i _ _ s r l).mp ((h i).trans ((k i).symm.trans l))
end Frame
structure Scene (V P L D : Type) extends Census V P where
  geom : Planes P L D
  pts : geom.pts=p
  order : geom.q=7
  planeCard : ∀ d, S p.ls (geom.plane d)=57
  labels : V → L
  labInj : ∀ i j, labels i=labels j → i=j
  incidence : ∀ a i, B a i=geom.line (labels i) a
  flagBit : ∀ i, flag i=0 ∨ flag i=1
  roots : S p.ls (fun a => if root a then (1:Int) else 0)=8
  openLines : L → Prop
  available : List L
  openCount : available.length=49
  avail : available.Nodup
  family : ∀ l, l∈available ↔ openLines l
  parallelRoot : ∀ l, openLines l → ∀ a, root a → geom.line l a=0
  exhaustive : ∀ l, (∀ a, root a → geom.line l a=0) →
    openLines l ∨ ∃ i, flag i=0 ∧ labels i=l
  allCount : ∀ a, ¬root a → toModel.val a+S available (fun r => geom.line r a)=57
  thin : ∀ a b, a ≠ b → S p.ls (fun i => geom.line a i * geom.line b i) ≤ 1
  distinguish : ∀ l k, (∀ a, root a → geom.line l a=0) →
    (∀ a, root a → geom.line k a=0) →
    (∀ x, flag x ≠ 0 → S p.ls (fun a => B a x*geom.line l a) =
      S p.ls (fun a => B a x*geom.line k a)) → l=k
  edge : ∀ i j, A i j=0 ∨ A i j=1
  noLoop : ∀ i, A i i=0
  packing : ∀ i j, i ≠ j → prod u A A i j + A i j + toModel.gram i j ≤ 1

namespace Scene
variable (g : Scene V P L D)
def Z (i : V) := g.flag i=0
theorem simple (i : V) (a : P) : g.B a i=0 ∨ g.B a i=1 := by
  rw [g.incidence];exact g.geom.lb _ _
theorem lineSize (l : L) : S g.p.ls (g.geom.line l)=8 := by
  have h := g.geom.size l;rw [g.order,g.pts] at h;exact h
theorem cov (a : P) (i : V) :
    g.H a i = 1-g.B a i-S g.u.ls (fun j => g.B a j*g.A i j) := by
  have := g.star a i;omega
theorem holeBits (a : P) (i : V) : g.H a i=0 ∨ g.H a i=1 := by
  have h := nn g.u.ls (fun j => g.B a j*g.A i j) (by
    intro j _;rcases g.simple j a with b|b <;> rcases g.edge i j with e|e <;> simp [b,e])
  have := g.nonneg a i
  have := g.simple i a
  have := g.star a i
  omega
theorem holeSize (i : V) : S g.p.ls (fun a => g.H a i)=8-8*g.flag i := by
  simp only [g.cov,sub,constant,g.wt]
  rw [swap]
  simp only [right,g.wt,scale,g.deg,g.fdegree,g.pc]
  omega
theorem fullOld (i : V) (v : ¬g.Z i) (a : P) : g.H a i=0 := by
  have t := term g.p.ls (fun x => g.H x i) (fun x _ => g.nonneg x i) a (g.p.all a)
  rw [g.holeSize] at t
  change g.H a i ≤ _ at t
  have := g.flagBit i;have := g.nonneg a i
  unfold Z at v;omega
def lines (i : V) := g.labels i :: ((g.u.ls.filter (fun j => g.A i j == 1)).map g.labels)
theorem listSum (i : V) (l : List V) (f : L → Int) :
    S ((l.filter (fun j => g.A i j == 1)).map g.labels) f =
      S l (fun j => f (g.labels j)*g.A i j) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    unfold S at *
    rcases g.edge i j with e|e <;> simp only [List.filter_cons,List.map_cons,List.sum_cons,e] <;>
      simp [-List.map_map,ih]
theorem listLen (i : V) (v : g.Z i) : (g.lines i).length=49 := by
  have h := g.listSum i g.u.ls (fun _ => 1)
  unfold Z at v
  simp only [constant,Int.mul_one,Int.one_mul,g.deg,g.fdegree,v] at h
  unfold lines
  rw [List.length_cons];omega
theorem lineHole (i : V) (v : g.Z i) : ∃ l, ∀ a, g.H a i=g.geom.line l a := by
  have w := g.geom.remainder (g.lines i) (fun a => g.H a i)
    (fun a => g.holeBits a i) (by
      intro a
      change g.H a i = 1 - (g.geom.line (g.labels i) a +
        S ((g.u.ls.filter (fun j => g.A i j == 1)).map g.labels) (fun l => g.geom.line l a))
      rw [g.listSum,g.cov];simp only [g.incidence];omega)
    (by intro d;rw [g.pts,g.order,g.planeCard,g.listLen i v];decide)
  have h := g.holeSize i
  unfold Z at v;rw [v] at h
  obtain ⟨l,a,_⟩ := g.geom.classify _ w (by rw [g.pts,g.order,h];decide)
    (by rw [g.pts,h];decide)
  exact ⟨l,fun x => congrFun a x⟩
def hole (i : V) : L :=
  if h : g.Z i then Classical.choose (g.lineHole i h) else g.labels i
theorem holeEq (i : V) (h : g.Z i) (a : P) : g.H a i=g.geom.line (g.hole i) a := by
  unfold hole;rw [dif_pos h];exact Classical.choose_spec (g.lineHole i h) a
theorem away (i : V) (h : g.Z i) (a : P) (r : g.root a) :
    g.geom.line (g.hole i) a=0 := by rw [← g.holeEq i h,g.noRootHole a i r]
theorem gramNN (i j : V) : 0≤g.gram i j := by
  apply nn; intro a _
  rcases g.simple i a with b|b <;> rcases g.simple j a with c|c <;> simp [b,c]
theorem pathNN (i j : V) : 0≤prod g.u g.A g.A i j := by
  apply nn;intro k _
  rcases g.edge i k with b|b <;> rcases g.edge k j with c|c <;> simp [b,c]
theorem off (i j : V) (d : i≠j) :
    prod g.u g.A g.A i j+g.A i j+g.gram i j+g.Q i j=1 := by
  have h := g.path i j
  simp only [eqI,if_neg d] at h
  unfold Model.gram;omega
theorem diag (i : V) : g.Q i i=1-g.flag i := by
  have k : prod g.u g.A g.A i i=g.d i := by
    rw [← g.deg]
    apply congrArg (S g.u.ls);funext j
    rw [g.sym j i];rcases g.edge i j with a|a <;> simp [a]
  have b : S g.p.ls (fun a => g.B a i*g.B a i)=8 := by
    rw [← g.wt i]
    apply congrArg (S g.p.ls);funext j
    rcases g.simple i j with a|a <;> simp [a]
  have h := g.path i i
  rw [k,b,g.noLoop,g.fdegree] at h
  simp [eqI] at h; omega
theorem binary (i j : V) : g.Q i j=0 ∨ g.Q i j=1 := by
  by_cases e : i=j
  · subst j;rw [g.diag];have := g.flagBit i;omega
  have := g.off i j e
  have := g.packing i j e
  have := g.pathNN i j
  have := g.gramNN i j
  have := g.edge i j
  omega
theorem emptyQ (i : V) (b : ¬g.Z i) (j : V) : g.Q i j=0 := by
  have a := term g.u.ls (g.Q i) (by intro k _;have := g.binary i k;omega) j (g.u.all j)
  rw [(g.forced i g.roots).2] at a
  have := g.flagBit i;have := g.binary i j;unfold Z at b;omega
theorem mass (i : V) (a : g.Z i) : S g.u.ls (g.Q i)=48 := by
  unfold Z at a;rw [(g.forced i g.roots).2,a];decide
theorem conflict (i j : V) (e : i ≠ j) (q : g.Q i j=1) :
    g.A i j=0 ∧ prod g.u g.A g.A i j=0 ∧ g.gram i j=0 := by
  have := g.gramNN i j;have := g.pathNN i j;have := g.edge i j
  have := g.off i j e;omega
theorem via (i j k : V) (a : g.A i k=1) (b : g.A k j=1) :
    1≤prod g.u g.A g.A i j := by
  have h := term g.u.ls (fun w => g.A i w*g.A w j) (by
    intro w _
    rcases g.edge i w with c|c <;> rcases g.edge w j with d|d <;> simp [c,d]) k (g.u.all k)
  change g.A i k*g.A k j ≤ prod g.u g.A g.A i j at h
  rw [a,b] at h;exact h
theorem present (i : V) (h : g.Z i) : ∃ j, g.Z j ∧ j ≠ i ∧ g.Q i j=1 := by
  obtain ⟨x,y,n,a,b⟩ := two g.u (g.Q i) (g.binary i) (by rw [g.mass i h]; decide)
  have f : ∀ t, g.Q i t=1 → g.Z t := by
    intro j e
    apply Classical.byContradiction
    intro t
    rw [g.qs,g.emptyQ j t] at e;contradiction
  by_cases r : x=i
  · subst x;exact ⟨y,f y b,Ne.symm n,b⟩
  · exact ⟨x,f x a,r,a⟩
theorem distinctR (a : P) (r s : L) (u : g.openLines r) (v : g.openLines s)
    (b : g.geom.line r a=1) : g.geom.line s a=1 ↔ s=r := by
  refine ⟨?_,fun e => by rw [e,b]⟩
  intro c
  have offroot : ¬g.root a := by
    intro e;rw [g.parallelRoot _ u _ e] at b;contradiction
  have h := g.allCount a offroot
  rw [g.regular] at h
  apply Classical.byContradiction;intro n
  have d : S g.available (fun t => eqI s t+eqI r t)=2 := by
    have sr := deltaAux g.available g.avail s (fun _ => 1)
    have rr := deltaAux g.available g.avail r (fun _ => 1)
    simp only [Int.mul_one,if_pos ((g.family _).mpr v)] at sr
    simp only [Int.mul_one,if_pos ((g.family _).mpr u)] at rr
    rw [add,sr,rr];decide
  have m := mono g.available (fun t => eqI s t+eqI r t) (fun t => g.geom.line t a) (by
    intro t _
    by_cases x : s=t
    · subst t;simp [eqI,c,Ne.symm n]
    by_cases y : r=t
    · subst t;simp [eqI,b,n]
    simp only [eqI,if_neg x,if_neg y];have := g.geom.lb t a;omega)
  omega
def frame : Frame V P L where
  toModel := g.toModel
  Z := g.Z
  lab := g.labels
  h := g.hole
  R := g.openLines
  inc a l := g.geom.line l a
  inj := g.labInj
  partition z a := g.exhaustive _ (g.away _ a)
  identify x z t := by
    unfold Model.overlap
    simp only [g.incidence,g.holeEq z t]
  separate z w a b e := by
    apply g.distinguish _ _ (g.away z a) (g.away w b)
    intro x u
    have y := e x u
    unfold Model.overlap at y
    simp only [g.holeEq z a,g.holeEq w b] at y
    exact y
  degreeZ z e := by unfold Z at e;rw [g.fdegree,e];decide
  degreeF z e := by unfold Z at e;rw [g.fdegree];have := g.flagBit z;omega
  noHole x h i := by
    unfold Model.overlap;simp only [g.fullOld x h,Int.mul_zero,constant]
  noQ := g.emptyQ
  simple := g.edge
  exclude x z w a b c := by
    apply Classical.byContradiction
    intro d
    rw [g.sym] at a
    have e := g.via z w x a b
    rw [(g.conflict z w d c).2.1] at e;omega
  pos i j := by
    apply nn
    intro k _
    rcases g.binary i k with a|a <;> rcases g.edge j k with b|b <;> simp [a,b]
  full l := by
    rw [← g.lineSize l]
    apply congrArg (S g.p.ls)
    funext x;rcases g.geom.lb l x with h|h <;> simp [h]
  thin := g.thin
  pair := g.present
  binary := g.binary
  hits a e := by
    obtain ⟨r,b,c⟩ := e
    have f : ¬g.root a := by
      intro h;rw [g.parallelRoot _ b _ h] at c;contradiction
    exact (g.loads a).trans (if_neg f)
  holeInc a z t := g.holeEq z t a
  noInc a z t := g.fullOld z t a
  locus r _ := pick g.p (g.geom.line r) (g.geom.lb r) (by rw [g.lineSize];decide)
  single := g.distinctR
  incBit a l := g.geom.lb l a
  mass := g.mass

theorem intrinsic (t : ∀ i j k, g.Q i j=1 → g.Q j k=1 → g.Q i k=1) :
    (∀ z, g.Z z → g.openLines (g.hole z)) ∧
    (∀ r, g.openLines r → ∃ z, g.Z z ∧ g.hole z=r) ∧
    ∀ z, g.Z z → ∀ w, g.Q z w=1 ↔ g.Z w ∧ g.hole z=g.hole w :=
  ⟨g.frame.absent t,g.frame.onto t,g.frame.fiber t⟩
end Scene
#print axioms Scene.lineHole
#print axioms Scene.intrinsic
namespace Readout
variable {X Y M C : Type}
def err (a b : C) : Int := if a=b then 0 else 1
def cost (x : Universe X) (y : Universe Y) (f : X → Y → Int) :=
  S x.ls (fun i => S y.ls (f i))
theorem decode (x : Universe X) (y : Universe Y) (nx : x.ls.length=8)
    (ny : y.ls.length=8) (f : M → X → Y → C)
    (rows : ∀ a b, a≠b → ∃ r, ∀ i, i≠r → ∀ j k,
      f a i j=f b i j → f a i k=f b i k → j=k)
    (a b : M) (l m n : X → Y → Int)
    (cover : ∀ i j, err (f a i j) (f b i j) ≤ l i j+m i j+n i j)
    (budget : cost x y l + cost x y m + cost x y n < 49) : a=b := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨r,u⟩ := rows a b ne
  have h := mono x.ls (fun i => 7-7*eqI r i)
    (fun i => S y.ls (fun j => l i j+m i j+n i j)) (by
      intro i _
      by_cases e : r=i
      · simp only [eqI,if_pos e];change (0:Int) ≤ S y.ls _
        apply nn; intro j _
        have := cover i j;unfold err at this;split at this <;> omega
      let d := fun j => 1-err (f a i j) (f b i j)
      have bnd : S y.ls d ≤ 1 := by
        apply Classical.byContradiction
        intro w
        obtain ⟨j,k,v,s,t⟩ := two y d (by
          intro j;unfold d err;split <;> decide) (by omega)
        apply v
        apply u i (Ne.symm e)
        · unfold d err at s;split at s <;> first | assumption | omega
        · unfold d err at t;split at t <;> first | assumption | omega
      have p := mono y.ls _ _ (fun j _ => cover i j)
      unfold d at bnd
      rw [sub,constant,ny] at bnd
      simp only [eqI,if_neg e];omega)
  rw [sub,scale,deltaOne,constant,nx] at h
  simp only [add] at h
  unfold cost at budget
  omega
end Readout
#print axioms Readout.decode
