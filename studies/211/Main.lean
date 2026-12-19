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
#print axioms Model.reciprocity
#print axioms Frame.criterion
#print axioms Frame.unique
