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

/- A chart for two directions off a line at infinity. -/
abbrev F := Fin 7
def lin (s a x : F) := s*x+a
def unit (s : F) : F := if s=0 then 0 else s*s*s*s*s
theorem cancel7 : ∀ s : F, s≠0 → ∀ x : F, unit s*(s*x)=x := by decide +kernel
theorem solve7 : ∀ u v c d : F, u≠v → c≠d →
    let s := (v-u)*unit (d-c)
    s≠0 ∧ lin s (u-s*c) d=v := by decide +kernel
theorem base7 : ∀ s u c : F, lin s (u-s*c) c=u := by decide +kernel
theorem distinct7 : ∀ s a x y : F, s≠0 → x≠y → lin s a x≠lin s a y := by
  decide +kernel
structure Relab (V : Type) where
  go : V → V
  back : V → V
  left : ∀ i, back (go i)=i
  right : ∀ i, go (back i)=i
namespace Relab
variable (r : Relab V)
def rev : Relab V := ⟨r.back,r.go,r.right,r.left⟩
theorem inj (x y : V) (e : r.go x=r.go y) : x=y := by
  rw [← r.left x,← r.left y,e]
theorem indicator (i j : V) : eqI (r.go i) (r.go j)=eqI i j := by
  by_cases e : i=j
  · subst j;simp [eqI]
  · have n : r.go i≠r.go j := fun d => e (r.inj i j d)
    simp [eqI,n,e]
theorem reindex (u : Universe V) (f : V → Int) :
    S u.ls (fun i => f (r.go i))=S u.ls f := by
  have z : ∀ j, S u.ls (fun i => eqI (r.go i) j)=1 := by
    intro j
    have h : (fun i => eqI (r.go i) j)=eqI (r.back j) := by
      funext i;rw [← r.indicator (r.back j) i,r.right]
      by_cases e : r.go i=j
      · rw [e]
      · simp [eqI,e,Ne.symm e]
    rw [h,deltaOne]
  have w := swap u.ls u.ls (fun i j => eqI (r.go i) j*f j)
  have t : ∀ j, S u.ls (fun i => eqI (r.go i) j*f j)=f j := by
    intro j;rw [Residue.right,z,Int.one_mul]
  simpa only [delta,t] using w
end Relab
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
structure Motion where
  line : Relab V
  point : Relab W
  preserve : ∀ i w, p.C (line.go i) (point.go w)=p.C i w
variable {p} {A : Matrix V}
namespace Motion
variable (m : p.Motion)
def pull (A : Matrix V) : Matrix V := fun i j => A (m.line.go i) (m.line.go j)
def rev : p.Motion where
  line := m.line.rev
  point := m.point.rev
  preserve i w := by
    have e := m.preserve (m.line.back i) (m.point.back w)
    rw [m.line.right,m.point.right] at e;exact e.symm
theorem undo (A : Matrix V) : m.rev.pull (m.pull A)=A := by
  funext i j;unfold pull;change A (m.line.go (m.line.back i)) (m.line.go (m.line.back j))=_
  rw [m.line.right,m.line.right]
theorem transport (h : p.Full A) : p.Full (m.pull A) where
  bitA i j := h.bitA _ _
  sym i j := h.sym _ _
  zero i := h.zero _
  regular i := (m.line.reindex p.lines (A (m.line.go i))).trans (h.regular _)
  spread i w := by
    have e := h.spread (m.line.go i) (m.point.go w)
    rw [← m.line.reindex p.lines] at e
    simp only [m.preserve] at e;exact e
  path i j := by
    have e := h.path (m.line.go i) (m.line.go j)
    rw [← m.line.reindex p.lines,← m.point.reindex p.points,m.line.indicator] at e
    simp only [m.preserve] at e;exact e
#print axioms transport
end Motion
theorem Full.avoid (h : p.Full A) (i j : V) (e : A i j=1) (w : W)
    (a : p.C j w=1) : p.C i w=0 := by
  have z := h.spread i w
  have t := term p.lines.ls (fun k => A i k*p.C k w) (by
    intro k _;rcases h.bitA i k with x|x <;> rcases p.binary k w with y|y <;> simp [x,y])
    j (p.lines.all j)
  dsimp only at t;rw [e,a] at t
  have := p.binary i w;omega
theorem Full.unique (h : p.Full A) (i j k : V) (e : A i j=1) (d : A i k=1)
    (w : W) (a : p.C j w=1) (b : p.C k w=1) : j=k := by
  apply Classical.byContradiction;intro n
  have t := atLeastTwo p.lines (fun l => A i l*p.C l w) (by
    intro l;rcases h.bitA i l with x|x <;> rcases p.binary l w with y|y <;> simp [x,y])
    j k n (by simp [e,a]) (by simp [d,b])
  have := h.spread i w;have := p.binary i w;omega
structure Pencil (p : Boundary V W) (o : V) where
  dir : W
  off : p.C o dir=0
  row : F → F → V
  onDir : ∀ b c, p.C (row b c) dir=1
  faithful : ∀ b c d e, row b c=row d e → b=d ∧ c=e
  cover : ∀ i, p.C i dir=1 → (∀ w, p.C i w=1 → p.C o w=0) → ∃ b c, row b c=i
variable {o : V}
namespace Pencil
variable (x : Pencil p o)
theorem select (h : p.Full A) : ∃ b c, A o (x.row b c)=1 := by
  have z := h.spread o x.dir
  rw [x.off] at z
  obtain ⟨i,e⟩ := pick p.lines (fun i => A o i*p.C i x.dir) (by
    intro i;rcases h.bitA o i with a|a <;> rcases p.binary i x.dir with b|b <;> simp [a,b])
    (by omega)
  have a := h.bitA o i
  have r : A o i=1 := by rcases a with a|a <;> simp [a] at e ⊢
  rw [r,Int.one_mul] at e
  obtain ⟨u,v,t⟩ := x.cover i e (h.avoid o i r)
  exact ⟨u,v,by rw [t,r]⟩
theorem one (h : p.Full A) (b c d e : F) (r : A o (x.row b c)=1)
    (s : A o (x.row d e)=1) : b=d ∧ c=e :=
  x.faithful _ _ _ _ (h.unique o _ _ r s x.dir (x.onDir _ _) (x.onDir _ _))
end Pencil
structure Chart (p : Boundary V W) (o : V) where
  X : Pencil p o
  Y : Pencil p o
  diff : ∀ b c a d, X.row b c≠Y.row a d
  meet : ∀ b c a, ∃ w, p.C (X.row b c) w=1 ∧ p.C (Y.row a c) w=1
  lift : ∀ s a b c : F, s≠0 → ∃ m : p.Motion, m.line.go o=o ∧
    (∀ u v, m.line.go (X.row u v)=X.row (lin s b u) (lin s c v)) ∧
    (∀ u v, m.line.go (Y.row u v)=Y.row (lin s a u) (lin s c v))
structure Slot where
  b : F
  c : F
  a : F
  d : F
  skew : c≠d
namespace Chart
variable (k : Chart p o)
def Pins (A : Matrix V) (r : Slot) :=
  A o (k.X.row r.b r.c)=1 ∧ A o (k.Y.row r.a r.d)=1
theorem existsSlot (h : p.Full A) : ∃ r, k.Pins A r := by
  obtain ⟨b,c,u⟩ := k.X.select h
  obtain ⟨a,d,v⟩ := k.Y.select h
  have n : c≠d := by
    intro e;subst d
    obtain ⟨w,l,r⟩ := k.meet b c a
    exact k.diff b c a c (h.unique o _ _ u v w l r)
  exact ⟨⟨b,c,a,d,n⟩,u,v⟩
theorem uniqueSlot (h : p.Full A) {r t : Slot} (u : k.Pins A r) (v : k.Pins A t) : r=t := by
  obtain ⟨l,m⟩ := k.X.one h _ _ _ _ u.1 v.1
  obtain ⟨s,w⟩ := k.Y.one h _ _ _ _ u.2 v.2
  cases r;cases t;simp_all
def Maps (r t : Slot) (m : p.Motion) :=
  m.line.go o=o ∧ m.line.go (k.X.row r.b r.c)=k.X.row t.b t.c ∧
  m.line.go (k.Y.row r.a r.d)=k.Y.row t.a t.d
theorem move (r t : Slot) : ∃ m, k.Maps r t m := by
  let s := (t.d-t.c)*unit (r.d-r.c)
  have z := solve7 t.c t.d r.c r.d t.skew r.skew
  obtain ⟨m,h,x,y⟩ := k.lift s (t.a-s*r.a) (t.b-s*r.b) (t.c-s*r.c) z.1
  refine ⟨m,h,?_,?_⟩
  · rw [x,base7,base7]
  · rw [y,base7];exact congrArg (k.Y.row t.a) z.2
variable {k} {r t : Slot} {m : p.Motion}
theorem Maps.rev (z : k.Maps r t m) : k.Maps t r m.rev := by
  have h : ∀ i j, m.line.go i=j → m.rev.line.go j=i := by
    intro i j e;subst j;exact m.line.left i
  exact ⟨h _ _ z.1,h _ _ z.2.1,h _ _ z.2.2⟩
theorem Maps.take (z : k.Maps r t m) (w : k.Pins A t) : k.Pins (m.pull A) r := by
  unfold Pins Motion.pull;rw [z.1,z.2.1,z.2.2];exact w
variable (k)
def Sol (p : Boundary V W) := {A : Matrix V // p.Full A}
def Fibre (t : Slot) := {A : Sol p // k.Pins A.val t}
def pos (A : Sol p) := Classical.choose (k.existsSlot A.property)
theorem pinned (A : Sol p) : k.Pins A.val (k.pos A) :=
  Classical.choose_spec (k.existsSlot A.property)
def send (r t : Slot) := Classical.choose (k.move r t)
theorem acts (r t : Slot) : k.Maps r t (k.send r t) := Classical.choose_spec (k.move r t)
def encode (t : Slot) (A : Sol p) : Slot × k.Fibre t :=
  let m := k.send t (k.pos A)
  ⟨k.pos A,⟨⟨m.pull A.val,m.transport A.property⟩,(k.acts _ _).take (k.pinned A)⟩⟩
def decode (t : Slot) (a : Slot × k.Fibre t) : Sol p :=
  let m := (k.send t a.1).rev
  ⟨m.pull a.2.val.val,m.transport a.2.val.property⟩
theorem decoded (t : Slot) (a : Slot × k.Fibre t) : k.Pins (k.decode t a).val a.1 :=
  (k.acts t a.1).rev.take a.2.property
theorem recover (t : Slot) (A : Sol p) : k.decode t (k.encode t A)=A :=
  Subtype.ext ((k.send t (k.pos A)).undo A.val)
theorem restore (t : Slot) (a : Slot × k.Fibre t) : k.encode t (k.decode t a)=a := by
  have z := k.uniqueSlot (k.decode t a).property (k.pinned _) (k.decoded t a)
  apply Prod.ext
  · exact z
  · apply Subtype.ext;apply Subtype.ext
    change (k.send t (k.pos (k.decode t a))).pull (k.decode t a).val=a.2.val.val
    rw [z];exact (k.send t a.1).rev.undo a.2.val.val
theorem factor (t : Slot) : ∃ f : Sol p → Slot × k.Fibre t, ∃ g : Slot × k.Fibre t → Sol p,
    (∀ a, g (f a)=a) ∧ (∀ b, f (g b)=b) :=
  ⟨k.encode t,k.decode t,k.recover t,k.restore t⟩
#print axioms factor
/- Exact enumeration, with one height omitted. -/
def skipAt (c : F) (n : Fin 6) : F :=
  ⟨if n.val<c.val then n.val else n.val+1, by split <;> omega⟩
theorem skip (c : F) (n : Fin 6) : c≠skipAt c n := by
  unfold skipAt;intro e;have := congrArg Fin.val e;dsimp only at this;split at this <;> omega
def rank (c d : F) (_h : c≠d) : Fin 6 :=
  ⟨if d.val<c.val then d.val else d.val-1, by split <;> omega⟩
theorem skipRank (c d : F) (h : c≠d) : skipAt c (rank c d h)=d := by
  have neq : c.val≠d.val := fun e => h (Fin.ext e)
  apply Fin.ext;unfold skipAt rank;dsimp only;split <;> (try split) <;> omega
theorem rankSkip (c : F) (n : Fin 6) : rank c (skipAt c n) (skip c n)=n := by
  apply Fin.ext;unfold rank skipAt;dsimp only;split <;> (try split) <;> omega
def pack {n : Nat} (a : F) (b : Fin n) : Fin (7*n) :=
  ⟨a.val+7*b.val,by omega⟩
def lo {n : Nat} (i : Fin (7*n)) : F := ⟨i.val%7,by omega⟩
def hi {n : Nat} (i : Fin (7*n)) : Fin n := ⟨i.val/7,by omega⟩
theorem packBoth {n : Nat} (i : Fin (7*n)) : pack (lo i) (hi i)=i := by
  apply Fin.ext;unfold pack lo hi;dsimp only;omega
theorem low {n : Nat} (a : F) (i : Fin n) : lo (pack a i)=a := by
  apply Fin.ext;unfold pack lo;dsimp only;omega
theorem high {n : Nat} (a : F) (i : Fin n) : hi (pack a i)=i := by
  apply Fin.ext;unfold pack hi;dsimp only;omega
def number (r : Slot) : Fin 2058 := pack r.b (pack r.c (pack r.a (rank r.c r.d r.skew)))
def cell (b c : F) (i : Fin 42) : Slot :=
  ⟨b,c,lo (n:=6) i,skipAt c (hi (n:=6) i),skip _ _⟩
def entry (i : Fin 2058) : Slot :=
  let j := hi (n:=294) i
  cell (lo (n:=294) i) (lo (n:=42) j) (hi (n:=42) j)
theorem cellId (b c : F) (i : Fin 42) :
    number (cell b c i)=pack b (pack c i) := by
  unfold number cell;dsimp only;rw [rankSkip,packBoth]
theorem entryId (i : Fin 2058) : number (entry i)=i := by
  unfold entry;try dsimp only
  rw [cellId,packBoth,packBoth]
theorem numberId (r : Slot) : entry (number r)=r := by
  cases r;unfold number entry cell;dsimp only;simp only [low,high,skipRank]
def Solutions (t : Slot) := k.Fibre t
theorem exactFactor (t : Slot) :
    ∃ f : Sol p → Fin 2058 × k.Fibre t, ∃ g : Fin 2058 × k.Fibre t → Sol p,
    (∀ a, g (f a)=a) ∧ (∀ b, f (g b)=b) := by
  refine ⟨fun a => (number (k.pos a),(k.encode t a).2),
    fun b => k.decode t (entry b.1,b.2),?_,?_⟩
  · intro a;dsimp only;rw [numberId];exact k.recover t a
  · intro b
    change (number (k.encode t (k.decode t (entry b.1,b.2))).1,
      (k.encode t (k.decode t (entry b.1,b.2))).2)=b
    rw [k.restore,entryId]
theorem singleFactor (t : Slot) (b c : F) :
    ∃ f : {A : Sol p // A.val o (k.X.row b c)=1} → Fin 42 × k.Fibre t,
    ∃ g : Fin 42 × k.Fibre t → {A : Sol p // A.val o (k.X.row b c)=1},
    (∀ a, g (f a)=a) ∧ (∀ v, f (g v)=v) := by
  let f := fun A : Sol p => pack (k.pos A).a (rank (k.pos A).c (k.pos A).d (k.pos A).skew)
  refine ⟨fun a => (f a.val,(k.encode t a.val).2),
    fun v => ⟨k.decode t (cell b c v.1,v.2),(k.decoded t (cell b c v.1,v.2)).1⟩,?_,?_⟩
  · intro a;apply Subtype.ext
    have z := k.X.one a.val.property _ _ _ _ (k.pinned a.val).1 a.property
    have w : cell b c (f a.val)=k.pos a.val := by
      have w1 : ∀ r : Slot, cell r.b r.c (pack r.a (rank r.c r.d r.skew))=r := by
        intro r;cases r;simp only [cell,low,high,skipRank]
      have w2 := w1 (k.pos a.val)
      exact (congrArg (fun l : F × F => cell l.1 l.2 (f a.val)) (Prod.ext z.1 z.2 : ((k.pos a.val).b,(k.pos a.val).c)=(b,c))).symm.trans w2
    dsimp only;rw [w];exact k.recover t a.val
  · intro v
    have z := k.restore t (cell b c v.1,v.2)
    apply Prod.ext
    · have l : k.pos (k.decode t (cell b c v.1,v.2))=cell b c v.1 :=
        congrArg Prod.fst z
      change f (k.decode t (cell b c v.1,v.2))=v.1
      unfold f;rw [l];unfold cell;dsimp only;rw [rankSkip,packBoth]
    · have l := congrArg Prod.snd z;exact l
#print axioms exactFactor
#print axioms singleFactor
end Chart
end Boundary
namespace Space
open Boundary
inductive Dir where
  | x (i j : F)
  | y (j : F)
  | z
  deriving DecidableEq
def vec : Dir → F × F × F
  | .x i j => (1,i,j)
  | .y j => (0,1,j)
  | .z => (0,0,1)
def dot (n d : Dir) : F :=
  (vec n).1*(vec d).1+(vec n).2.1*(vec d).2.1+(vec n).2.2*(vec d).2.2
inductive Pt where
  | inf (d : Dir)
  | aff (x y z : F)
  deriving DecidableEq
inductive Ln where
  | inf (n : Dir)
  | aff (d : Dir) (b c : F)
  deriving DecidableEq
def intercept (d : Dir) (x y z : F) : F × F :=
  match d with
  | .x i j => (y-i*x,z-j*x)
  | .y j => (x,z-j*y)
  | .z => (x,y)
def inc : Ln → Pt → Int
  | .inf n,.inf d => if dot n d=0 then 1 else 0
  | .inf _,.aff .. => 0
  | .aff d _ _,.inf e => if d=e then 1 else 0
  | .aff d b c,.aff x y z => if intercept d x y z=(b,c) then 1 else 0
variable (l : Universe Ln) (q : Universe Pt)
def pg : Boundary Ln Pt where
  lines := l
  points := q
  C := inc
  binary i w := by cases i <;> cases w <;> simp only [inc] <;> try split
                   all_goals simp
def origin : Ln := .inf (.x 1 0)
def dx : Dir := .x 0 0
def dy : Dir := .y 0
theorem through (n : Dir) :
    ∃ d, inc (.inf n) (.inf d)=1 ∧ inc origin (.inf d)=1 := by
  have a : ∀ i j : F, (dot (.x i j) (.x 6 ((i-1)*unit j))=0 ∨ dot (.x i j) .z=0) := by
    decide +kernel
  have b : ∀ j : F, (dot (.y j) (.x 6 (unit j))=0 ∨ dot (.y j) .z=0) := by
    decide +kernel
  have h : ∃ k : F, dot n (.x 6 k)=0 ∨ dot n .z=0 := by
    cases n with
    | x i j => exact ⟨_,a i j⟩
    | y j => exact ⟨_,b j⟩
    | z => exact ⟨0,.inl rfl⟩
  obtain ⟨k,r|r⟩ := h
  · exact ⟨.x 6 k,by simp [inc,r],by exact (show ∀ u, inc origin (.inf (.x 6 u))=1 by decide) k⟩
  · exact ⟨.z,by simp [inc,r],by decide⟩
def pencil (d : Dir) (e : inc origin (.inf d)=0) : (pg l q).Pencil origin where
  dir := .inf d
  off := e
  row := Ln.aff d
  onDir b c := by simp [pg,inc]
  faithful b c a z h := by simpa using h
  cover i h r := by
    cases i with
    | inf n =>
      obtain ⟨v,w,z⟩ := through n
      have : inc origin (.inf v)=0 := r (.inf v) w
      omega
    | aff u b c =>
      change inc (.aff u b c) (.inf d)=1 at h
      by_cases a : u=d
      · subst u;exact ⟨b,c,rfl⟩
      · simp [inc,a] at h
def inv (s t x : F) := unit s*(x-t)
theorem inv7 : ∀ s t x : F, s≠0 →
    inv s t (lin s t x)=x ∧ lin s t (inv s t x)=x := by decide +kernel
theorem affine7 : ∀ s t x y : F, lin s t (x-y)=lin s t x-s*y := by decide +kernel
theorem product7 : ∀ s a i x : F, i*lin s a x=lin s (i*a) (i*x) := by decide +kernel
theorem sub7 : ∀ s b u x : F, lin s (b-u) x=lin s b x-u := by decide +kernel
theorem linear (s b a i y x : F) :
    lin s b y-i*lin s a x=lin s (b-i*a) (y-i*x) := by
  rw [product7,sub7,affine7]
  exact (show ∀ u v w : F, u-(v+w)=u-v-w by decide) _ _ _
def pointMap (f : F → F → F) (a b c : F) : Pt → Pt
  | .inf d => .inf d
  | .aff x y z => .aff (f a x) (f b y) (f c z)
def lineMap (f : F → F → F) (a b c : F) : Ln → Ln
  | .inf n => .inf n
  | .aff d u v => .aff d (f (intercept d a b c).1 u) (f (intercept d a b c).2 v)
def pm (s a b c : F) (h : s≠0) : Relab Pt where
  go := pointMap (lin s) a b c
  back := pointMap (inv s) a b c
  left i := by cases i <;> simp [pointMap,fun t x => (inv7 s t x h).1]
  right i := by cases i <;> simp [pointMap,fun t x => (inv7 s t x h).2]
def lm (s a b c : F) (h : s≠0) : Relab Ln where
  go := lineMap (lin s) a b c
  back := lineMap (inv s) a b c
  left i := by cases i <;> simp [lineMap,fun t x => (inv7 s t x h).1]
  right i := by cases i <;> simp [lineMap,fun t x => (inv7 s t x h).2]
theorem eq7 (s : F) (h : s≠0) (t x y : F) : lin s t x=lin s t y ↔ x=y := by
  constructor
  · intro e;apply Classical.byContradiction;intro n;exact distinct7 s t x y h n e
  · intro e;rw [e]
def motion (s a b c : F) (h : s≠0) : (pg l q).Motion where
  line := lm s a b c h
  point := pm s a b c h
  preserve i w := by
    cases i with
    | inf n => cases w <;> rfl
    | aff d u v =>
      cases w with
      | inf e => rfl
      | aff x y z =>
        cases d <;> simp only [pg,lm,pm,lineMap,pointMap,inc,intercept,linear,Prod.mk.injEq,eq7 s h]
theorem zero7 : ∀ x : F, x-0*x=x ∧ 0*x=0 ∧ x-0=x := by decide
def chart : (pg l q).Chart origin where
  X := pencil l q dx (by decide)
  Y := pencil l q dy (by decide)
  diff b c a d := by simp [pencil,dx,dy]
  meet b c a := by
    refine ⟨.aff a b c,?_,?_⟩ <;>
      simp [pg,pencil,dx,dy,inc,intercept,fun x => (zero7 x).2.1,fun x => (zero7 x).2.2]
  lift s a b c h := by
    refine ⟨motion l q s a b c h,rfl,?_,?_⟩ <;> intro u v <;>
      simp [motion,lm,lineMap,pencil,dx,dy,intercept,fun x => (zero7 x).2.1,fun x => (zero7 x).2.2]
#print axioms chart
theorem splitPG (t : Slot) :
    ∃ f : Chart.Sol (pg l q) → Fin 2058 × (chart l q).Fibre t,
    ∃ g : Fin 2058 × (chart l q).Fibre t → Chart.Sol (pg l q),
      (∀ a, g (f a)=a) ∧ (∀ b, f (g b)=b) :=
  (chart l q).exactFactor t
#print axioms splitPG
end Space
namespace Grid
abbrev I := Fin 64
def ids : Universe I where
  ls := List.ofFn (fun i => i)
  all i := List.mem_ofFn.mpr ⟨i,rfl⟩
  distinct := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj h;rw [List.getElem_ofFn,List.getElem_ofFn]
    intro e;have := congrArg Fin.val e;dsimp only at this;omega
abbrev Mat := I → I → Int
def om := fun (i : I) => i.val/8
def ht := fun (i : I) => i.val%8
def H (i j : I) := eqI (om i) (om j)+eqI (ht i) (ht j)
structure Net (R : Mat) : Prop where
  bit : ∀ i j, R i j=0 ∨ R i j=1
  sym : ∀ i j, R i j=R j i
  zero : ∀ i, R i i=0
  deg : ∀ i, S ids.ls (R i)=7
  path : ∀ i j, S ids.ls (fun k => R i k*R k j)+R i j+H i j=8*eqI i j+1
  spread : ∀ i j, S ids.ls (fun k => R i k*H k j)=2-H i j
variable {R : Mat} (h : Net R)
include h
theorem tri (i j k : I) (a : R i j=1) (b : R j k=1) (c : R k i=1) : False := by
  have d := term ids.ls (fun l => R i l*R l k) (by
    intro l _;rcases h.bit i l with x|x <;> rcases h.bit l k with y|y <;> simp [x,y]) j (ids.all j)
  have n : i≠k := by intro e;subst k;rw [h.zero] at c;contradiction
  have t := h.path i k;rw [h.sym i k,c,show eqI i k=0 from if_neg n] at t
  have u : 0≤H i k := by unfold H eqI;split <;> split <;> omega
  dsimp only at d;rw [a,b] at d;omega
def walk (R : Mat) (i j k l m : I) := R i j*(R j k*(R k l*(R l m*R m i)))
def total (f : I → I → I → I → I → Int) :=
  S ids.ls (fun i => S ids.ls (fun j => S ids.ls (fun k =>
    S ids.ls (fun l => S ids.ls (fun m => f i j k l m)))))
def turn (f : I → I → I → I → I → Int) := fun i j k l m => f j k l m i
omit h in
theorem rotate (f : I → I → I → I → I → Int) : total (turn f)=total f := by
  unfold total turn;rw [swap];congr 1;funext i
  rw [swap];congr 1;funext j;rw [swap];congr 1;funext k;rw [swap]
def first (R : Mat) (i j k l m : I) :=
  if i<j ∧ i<k ∧ i<l ∧ i<m then walk R i j k l m else 0
omit h in
theorem rot (R : Mat) (i j k l m : I) : walk R i j k l m=walk R j k l m i := by
  unfold walk;rw [Int.mul_comm (R i j)];simp only [Int.mul_assoc]
theorem separated (i j k l m : I) (z : walk R i j k l m≠0) : i≠j ∧ i≠k := by
  constructor
  · intro e;subst j;simp [walk,h.zero] at z
  · intro e;subst k
    have a := (h.bit i l).resolve_left (by intro a;simp [walk,a] at z)
    have b := (h.bit l m).resolve_left (by intro a;simp [walk,a] at z)
    have c := (h.bit m i).resolve_left (by intro a;simp [walk,a] at z)
    exact tri h i l m a b c
theorem markOnce (i j k l m : I) :
    walk R i j k l m=first R i j k l m+first R j k l m i+first R k l m i j+
      first R l m i j k+first R m i j k l := by
  unfold first
  rw [← rot R l m i j k,← rot R k l m i j,← rot R j k l m i,← rot R i j k l m]
  by_cases z : walk R i j k l m=0
  · simp [z]
  have a := separated h i j k l m z
  rw [rot] at z;have b := separated h j k l m i z
  rw [rot] at z;have c := separated h k l m i j z
  rw [rot] at z;have d := separated h l m i j k z
  rw [rot] at z;have e := separated h m i j k l z
  clear z;rcases a with ⟨a1,a2⟩;rcases b with ⟨b1,b2⟩;rcases c with ⟨c1,c2⟩
  rcases d with ⟨d1,d2⟩;rcases e with ⟨e1,e2⟩
  let n0 := i.val
  let n1 := min n0 j.val
  let n2 := min n1 k.val
  let n3 := min n2 l.val
  let n4 := min n3 m.val
  have win : n4=i.val ∨ n4=j.val ∨ n4=k.val ∨ n4=l.val ∨ n4=m.val := by
    unfold n4 n3 n2 n1 n0;omega
  have lei : n4≤i.val := by unfold n4 n3 n2 n1 n0;omega
  have lej : n4≤j.val := by unfold n4 n3 n2 n1 n0;omega
  have lek : n4≤k.val := by unfold n4 n3 n2 n1 n0;omega
  have lel : n4≤l.val := by unfold n4 n3 n2 n1 n0;omega
  have lem : n4≤m.val := by unfold n4 n3 n2 n1 n0;omega
  simp only [Fin.lt_def,Ne,Fin.ext_iff] at a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 ⊢
  rcases win with w|w|w|w|w
  · have uj : i.val<j.val := by omega
    have uk : i.val<k.val := by omega
    have ul : i.val<l.val := by omega
    have um : i.val<m.val := by omega
    rw [if_pos (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)];omega
  · have ui : j.val<i.val := by omega
    have uk : j.val<k.val := by omega
    have ul : j.val<l.val := by omega
    have um : j.val<m.val := by omega
    rw [if_neg (by omega),if_pos (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)];omega
  · have ui : k.val<i.val := by omega
    have uj : k.val<j.val := by omega
    have ul : k.val<l.val := by omega
    have um : k.val<m.val := by omega
    rw [if_neg (by omega),if_neg (by omega),if_pos (by omega),if_neg (by omega),if_neg (by omega)];omega
  · have ui : l.val<i.val := by omega
    have uj : l.val<j.val := by omega
    have uk : l.val<k.val := by omega
    have um : l.val<m.val := by omega
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),if_neg (by omega)];omega
  · have ui : m.val<i.val := by omega
    have uj : m.val<j.val := by omega
    have uk : m.val<k.val := by omega
    have ul : m.val<l.val := by omega
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)];omega
theorem byFive : ∃ t : Int, total (walk R)=5*t := by
  let f := first R
  have e : walk R=(fun i j k l m => f i j k l m+turn f i j k l m+
      turn (turn f) i j k l m+turn (turn (turn f)) i j k l m+
      turn (turn (turn (turn f))) i j k l m) := by
    funext i j k l m;exact markOnce h i j k l m
  refine ⟨total f,?_⟩
  rw [e];unfold total;simp only [add]
  change total f+total (turn f)+total (turn (turn f))+total (turn (turn (turn f)))+
    total (turn (turn (turn (turn f))))=5*total f
  simp only [rotate];omega
def step (R X : Mat) : Mat := prod ids R X
theorem expand (a b c d : Int) (i j : I) :
    step R (fun k l => a*eqI k l+b*R k l+c+d*H k l) i j=
    a*R i j+b*(8*eqI i j+1-R i j-H i j)+7*c+d*(2-H i j) := by
  have e : S ids.ls (fun k => R i k*eqI k j)=R i j := by
    have s : ∀ k, R i k*eqI k j=eqI j k*R i k := by
      intro k;by_cases z : k=j
      · subst k;simp [eqI]
      · simp [eqI,z,Ne.symm z]
    simp only [s,delta]
  have t := h.path i j
  have y : S ids.ls (fun k => R i k*R k j)=8*eqI i j+1-R i j-H i j := by omega
  unfold step prod
  simp only [Int.mul_add,add,Int.mul_left_comm (R i _) a,Int.mul_left_comm (R i _) b,
    Int.mul_left_comm (R i _) d,scale,e,y,right,h.deg,h.spread]
theorem fourth :
    step R (step R (step R R))=(fun i j => 72*eqI i j+(-17)*R i j+41+(-11)*H i j) := by
  have two : step R R=(fun i j => 8*eqI i j+(-1)*R i j+1+(-1)*H i j) := by
    funext i j;have := h.path i j;unfold step prod;omega
  have three : step R (step R R)=(fun i j => (-8)*eqI i j+9*R i j+4+2*H i j) := by
    funext i j;rw [two,expand h];omega
  funext i j;rw [three,expand h];omega
theorem impossible : False := by
  have e : ∀ i, step R (step R (step R (step R R))) i i=168 := by
    intro i;rw [fourth h,expand h,h.zero,show H i i=2 by simp [H,eqI],show eqI i i=1 from if_pos rfl]
    decide
  have z : total (walk R)=10752 := by
    unfold total walk;simp only [scale]
    change S ids.ls (fun i => step R (step R (step R (step R R))) i i)=10752
    simp only [e,constant,ids,List.length_ofFn];decide
  obtain ⟨t,y⟩ := byFive h;omega
#print axioms impossible
end Grid
namespace Grid
def ind (a b : Nat) : Int := if a=b then 1 else 0
theorem census : ∀ u : Fin 8,
    S (List.ofFn (fun i : I => i)) (fun i => ind u.val (om i))=8 ∧
    S (List.ofFn (fun i : I => i)) (fun i => ind u.val (ht i))=8 := by decide +kernel
theorem stripe (i : I) :
    S ids.ls (fun j => eqI (om i) (om j))=8 ∧ S ids.ls (fun j => eqI (ht i) (ht j))=8 := by
  have e : ∀ x y : Nat, ind x y=eqI x y := by
    intro x y;by_cases h : x=y <;> simp [ind,eqI,h]
  have x := (census ⟨om i,by unfold om;omega⟩).1
  have y := (census ⟨ht i,by unfold ht;omega⟩).2
  simp only [e] at x y;exact ⟨x,y⟩
theorem symI (x y : Nat) : eqI x y=eqI y x := by
  by_cases e : x=y
  · subst x;rfl
  · simp [eqI,e,Ne.symm e]
theorem diagonal (x y : Nat) : 0≤eqI x y := by unfold eqI;split <;> decide
structure Thin (R : Mat) : Prop where
  bit : ∀ i j, R i j=0 ∨ R i j=1
  sym : ∀ i j, R i j=R j i
  zero : ∀ i, R i i=0
  bound : ∀ i j, i≠j → S ids.ls (fun k => R i k*R k j)+R i j+H i j≤1
  rows : ∀ i j, S ids.ls (fun k => R i k*eqI (om k) (om j))=1-eqI (om i) (om j)
  cols : ∀ i j, S ids.ls (fun k => R i k*eqI (ht k) (ht j))=1-eqI (ht i) (ht j)
variable {R : Mat}
theorem Thin.degree (h : Thin R) (i : I) : S ids.ls (R i)=7 := by
  have z := congrArg (S ids.ls) (funext (h.rows i))
  rw [swap,sub,constant,(stripe i).1] at z
  have e : ∀ k, S ids.ls (fun j => R i k*eqI (om k) (om j))=R i k*8 := by
    intro k;rw [scale,(stripe k).1]
  simp only [e,right] at z
  rw [show ids.ls.length=64 by rw [ids,List.length_ofFn]] at z;omega
theorem Thin.full (h : Thin R) : Net R where
  bit := h.bit
  sym := h.sym
  zero := h.zero
  deg := h.degree
  spread i j := by
    unfold H;simp only [Int.mul_add,add,h.rows,h.cols];omega
  path i j := by
    have t := extSum ids (fun u => S ids.ls (fun k => R i k*R k u)+R i u+H i u)
      (fun u => 8*eqI i u+1) (by
        intro u;dsimp only;by_cases e : i=u
        · subst u
          have w : (fun k => R i k*R k i)=R i := by
            funext k;rw [h.sym k i];rcases h.bit i k with a|a <;> simp [a]
          rw [w,h.degree,h.zero];simp [H,eqI]
        · rw [show eqI i u=0 from if_neg e];have := h.bound i u e;omega) (by
        rw [add,add,add,swap,scale,deltaOne,constant]
        have y : ∀ k, S ids.ls (fun u => R i k*R k u)=R i k*7 := by
          intro k;rw [scale,h.degree]
        have z : S ids.ls (H i)=16 := by unfold H;rw [add,(stripe i).1,(stripe i).2];decide
        simp only [y,right,h.degree,z]
        rw [show ids.ls.length=64 by rw [ids,List.length_ofFn]];decide)
    exact congrFun t j
theorem Thin.never (h : Thin R) : False := impossible h.full
#print axioms Thin.never
end Grid
namespace Grid
open Boundary
variable {V W : Type} {p : Boundary V W} {A : Matrix V}
theorem injectSum (u : Universe V) (f : I → V) (a : ∀ i j, f i=f j → i=j)
    (z : V → Int) (b : ∀ v, z v=0 ∨ z v=1) : S ids.ls (fun i => z (f i))≤S u.ls z := by
  have t := swap ids.ls u.ls (fun i v => eqI (f i) v*z v)
  simp only [delta] at t;rw [t]
  apply mono;intro v _;dsimp only
  by_cases e : ∃ i, f i=v
  · obtain ⟨i,rfl⟩ := e
    have w : ∀ j, eqI (f j) (f i)=eqI j i := by
      intro j;by_cases r : j=i
      · subst j;simp [eqI]
      · simp [eqI,r,show f j≠f i from fun g => r (a j i g)]
    have q : ∀ j, eqI (f j) (f i)=eqI i j := by
      intro j;rw [w];by_cases r : j=i
      · subst j;rfl
      · simp [eqI,r,Ne.symm r]
    simp only [q,right,deltaOne,Int.one_mul,Int.le_refl]
  · have r : ∀ i, eqI (f i) v=0 := fun i => if_neg (fun t => e ⟨i,t⟩)
    simp only [r,Int.zero_mul,constant,Int.mul_zero];have := b v;omega
structure Table (p : Boundary V W) where
  line : I → V
  inj : ∀ i j, line i=line j → i=j
  row : I → W
  col : I → W
  x : ∀ i j, p.C (line i) (row j)=eqI (om i) (om j)
  y : ∀ i j, p.C (line i) (col j)=eqI (ht i) (ht j)
namespace Table
variable (g : Table p)
def mat (A : Matrix V) : Mat := fun i j => A (g.line i) (g.line j)
theorem overlap (i j : I) (n : i≠j) : H i j≤S p.points.ls (fun w => p.C (g.line i) w*p.C (g.line j) w) := by
  have b : ∀ w ∈ p.points.ls, 0≤p.C (g.line i) w*p.C (g.line j) w := by
    intro w _;rcases p.binary (g.line i) w with a|a <;> rcases p.binary (g.line j) w with r|r <;> simp [a,r]
  have r := term p.points.ls _ b (g.row j) (p.points.all _)
  have c := term p.points.ls _ b (g.col j) (p.points.all _)
  simp only [g.x,g.y,show ∀ a : Nat, eqI a a=1 from fun a => if_pos rfl,Int.mul_one] at r c
  unfold H
  by_cases a : om i=om j
  · have t : ht i≠ht j := by intro t;apply n;apply Fin.ext;unfold om at a;unfold ht at t;omega
    rw [show eqI (ht i) (ht j)=0 from if_neg t];omega
  · rw [show eqI (om i) (om j)=0 from if_neg a];omega
def Closed (A : Matrix V) (w : W) := ∀ i v, A (g.line i) v=1 → p.C v w=1 → ∃ j, g.line j=v
theorem exactRow (h : p.Full A) (w : W) (z : g.Closed A w) (i : I) :
    S ids.ls (fun k => A (g.line i) (g.line k)*p.C (g.line k) w)=1-p.C (g.line i) w := by
  have b : ∀ v, A (g.line i) v*p.C v w=0 ∨ A (g.line i) v*p.C v w=1 := by
    intro v;rcases h.bitA (g.line i) v with a|a <;> rcases p.binary v w with r|r <;> simp [a,r]
  have t := injectSum p.lines g.line g.inj _ b
  have s := h.spread (g.line i) w
  have d := nn ids.ls (fun k => A (g.line i) (g.line k)*p.C (g.line k) w) (by
    intro k _;dsimp only;have := b (g.line k);omega)
  rcases p.binary (g.line i) w with a|a
  · obtain ⟨v,e⟩ := pick p.lines _ b (by omega)
    have r : A (g.line i) v=1 ∧ p.C v w=1 := by
      rcases h.bitA (g.line i) v with l|l <;> rcases p.binary v w with m|m <;> simp [l,m] at e ⊢
    obtain ⟨j,rfl⟩ := z i v r.1 r.2
    have y := term ids.ls (fun k => A (g.line i) (g.line k)*p.C (g.line k) w)
      (by intro k _;dsimp only;have := b (g.line k);omega) j (ids.all j)
    dsimp only at y;omega
  · omega
theorem obstruct (h : p.Full A) (r : ∀ j, g.Closed A (g.row j)) (c : ∀ j, g.Closed A (g.col j)) : False := by
  apply Thin.never (R:=g.mat A)
  refine ⟨fun i j => h.bitA _ _,fun i j => h.sym _ _,fun i => h.zero _,?_,?_,?_⟩
  · intro i j n
    have a := h.path (g.line i) (g.line j)
    rw [show eqI (g.line i) (g.line j)=0 from if_neg (fun e => n (g.inj i j e))] at a
    have b := injectSum p.lines g.line g.inj (fun v => A (g.line i) v*A (g.line j) v) (by
      intro v;rcases h.bitA (g.line i) v with l|l <;> rcases h.bitA (g.line j) v with m|m <;> simp [l,m])
    have := g.overlap i j n;dsimp only at b;have := h.sym (g.line i) (g.line j)
    unfold mat;simp only [show ∀ k, A (g.line k) (g.line j)=A (g.line j) (g.line k) from fun k => h.sym _ _]
    omega
  · intro i j;simpa only [mat,g.x] using g.exactRow h _ (r j) i
  · intro i j;simpa only [mat,g.y] using g.exactRow h _ (c j) i
#print axioms obstruct
end Table
end Grid
namespace Space
open Boundary Grid
def twist (s : F) : Dir → Dir
  | .x i j => .x i (s*j)
  | .y j => .y (s*j)
  | .z => .z
def raiseP (s r : F) : Pt → Pt
  | .inf d => .inf (twist r d)
  | .aff x y z => .aff (s*x) (s*y) z
def last (s : F) : Dir → F → F
  | .z,v => s*v
  | _,v => v
def raiseL (s r : F) : Ln → Ln
  | .inf n => .inf (twist s n)
  | .aff d u v => .aff (twist r d) (s*u) (last s d v)
theorem opposite : ∀ s : F, s≠0 → ∀ i : F, s*(unit s*i)=i := by decide +kernel
theorem roundP (s r : F) (a : ∀ i, r*(s*i)=i) (b : ∀ i, s*(r*i)=i) (w : Pt) :
    raiseP r s (raiseP s r w)=w := by
  cases w with
  | inf d => cases d <;> simp [raiseP,twist,b]
  | aff _ _ _ => simp [raiseP,a]
theorem roundL (s r : F) (a : ∀ i, r*(s*i)=i) (b : ∀ i, s*(r*i)=i) (w : Ln) :
    raiseL r s (raiseL s r w)=w := by
  cases w with
  | inf d => cases d <;> simp [raiseL,twist,a]
  | aff d u v => cases d <;> simp [raiseL,twist,last,a,b]
theorem nz7 : ∀ s i : F, s≠0 → (s*i=0 ↔ i=0) := by decide +kernel
theorem distinctMul : ∀ s r i : F, s≠r → s*i=r*i → i=0 := by decide +kernel
theorem unitNe : ∀ s r : F, s≠r → unit s≠unit r := by decide +kernel
theorem unitNz : ∀ s : F, s≠0 → unit s≠0 := by decide +kernel
theorem zz : ∀ s : F, s*0=0 := by decide
theorem cancelPair : ∀ s u v : F, s≠0 → s*u*(unit s*v)=u*v := by decide +kernel
theorem cancelOther : ∀ s u v : F, s≠0 → unit s*u*(s*v)=u*v := by decide +kernel
theorem distribute7 : ∀ s i x y : F, s*y-i*(s*x)=s*(y-i*x) := by decide +kernel
theorem mulEq (s : F) (h : s≠0) (x y : F) : s*x=s*y ↔ x=y := by
  constructor
  · intro e;have := congrArg (fun a => unit s*a) e
    simpa only [cancel7 s h] using this
  · intro e;rw [e]
theorem normalDot (s : F) (h : s≠0) (n d : Dir) :
    dot (twist s n) (twist (unit s) d)=0 ↔ dot n d=0 := by
  have a : ∀ u v : F, u*0+v*0=0 := by decide
  have b : ∀ u : F, 0+u=u ∧ u+0=u ∧ 1*u=u ∧ u*1=u ∧ 0*u=0 := by decide
  cases n <;> cases d <;> simp only [dot,vec,twist, cancelPair s _ _ h,
    a,fun u => (b u).1,fun u => (b u).2.1,fun u => (b u).2.2.1,fun u => (b u).2.2.2.1,
    fun u => (b u).2.2.2.2,zz,fun u => nz7 s u h,fun u => nz7 (unit s) u (unitNz s h)]
variable (l : Universe Ln) (q : Universe Pt)
def axial (s : F) (h : s≠0) : (pg l q).Motion where
  line := ⟨raiseL s (unit s),raiseL (unit s) s,roundL _ _ (cancel7 s h) (opposite s h),
    roundL _ _ (opposite s h) (cancel7 s h)⟩
  point := ⟨raiseP s (unit s),raiseP (unit s) s,roundP _ _ (cancel7 s h) (opposite s h),
    roundP _ _ (opposite s h) (cancel7 s h)⟩
  preserve i w := by
    cases i with
    | inf n =>
      cases w with
      | inf d => simp only [pg,raiseP,raiseL,inc,normalDot s h]
      | aff _ _ _ => rfl
    | aff d u v =>
      cases w with
      | inf e =>
        have eq : twist (unit s) d=twist (unit s) e ↔ d=e := by
          cases d <;> cases e <;> simp [twist,mulEq (unit s) (unitNz s h)]
        simp only [pg,raiseP,raiseL,inc,eq]
      | aff x y z =>
        cases d <;> simp only [pg,raiseP,raiseL,inc,twist,intercept,last,
          distribute7,cancelOther s _ _ h,Prod.mk.injEq,mulEq s h]
#print axioms axial
abbrev B := Fin 8
def small (a : B) : F := ⟨a.val%7,by omega⟩
def up (a : F) : B := ⟨a.val,by omega⟩
def normal (a : B) : Dir := if a=7 then .y 0 else .x (small a) 0
def slope (i : F) : B := if i=0 then 7 else up (0-unit i)
def ray (a : B) : Dir := if a=0 then .y 0 else .x (0-unit (small a)) 0
def axis (b : B) : Pt := if b=7 then .inf .z else .aff 0 0 (small b)
def strand (a b : B) : Ln :=
  if b=7 then .inf (normal a) else .aff (ray a) 0 (small b)
def fst (i : I) : B := ⟨om i,by unfold om;omega⟩
def snd (i : I) : B := ⟨ht i,by unfold ht;omega⟩
def num (a b : B) : I := ⟨8*a.val+b.val,by omega⟩
theorem fstNum (a b : B) : fst (num a b)=a := by
  apply Fin.ext;change (8*a.val+b.val)/8=a.val;omega
theorem sndNum (a b : B) : snd (num a b)=b := by
  apply Fin.ext;change (8*a.val+b.val)%8=b.val;omega
theorem incidenceCheck : ∀ a b d : B,
    inc (strand a b) (.inf (ray d))=ind a.val d.val ∧
    inc (strand a b) (axis d)=ind b.val d.val := by decide +kernel
theorem idI (a b : Nat) : ind a b=eqI a b := by
  by_cases e : a=b <;> simp [ind,eqI,e]
theorem labels (i j : I) :
    inc (strand (fst i) (snd i)) (.inf (ray (fst j)))=eqI (om i) (om j) ∧
    inc (strand (fst i) (snd i)) (axis (snd j))=eqI (ht i) (ht j) :=
  ⟨(incidenceCheck _ _ _).1.trans (idI _ _),(incidenceCheck _ _ _).2.trans (idI _ _)⟩
def grid : Table (pg l q) where
  line i := strand (fst i) (snd i)
  inj i j e := by
    have r := (labels i j).1;have c := (labels i j).2
    rw [e,(labels j j).1] at r;rw [e,(labels j j).2] at c
    have a : om i=om j := by apply Classical.byContradiction;intro z;simp [eqI,z] at r
    have b : ht i=ht j := by apply Classical.byContradiction;intro z;simp [eqI,z] at c
    apply Fin.ext;unfold om at a;unfold ht at b;omega
  row i := .inf (ray (fst i))
  col i := axis (snd i)
  x i j := (labels i j).1
  y i j := (labels i j).2
theorem stationary : ∀ s : F, ∀ a b : B,
    raiseL s (unit s) (strand a b)=strand a b ∧
    raiseP s (unit s) (.inf (ray a)) = .inf (ray a) ∧
    raiseP s (unit s) (axis b)=axis b := by
  intro s a b
  unfold strand normal axis ray;split <;> split <;> (try split) <;> simp_all [raiseL,raiseP,twist,zz,last]
def top : Ln := .inf .z
def pole : Ln := .aff .z 0 0
theorem axes : ∀ a b : B, inc top (.inf (ray a))=1 ∧ inc pole (axis b)=1 := by decide +kernel
theorem tags : ∀ i j : F,
    strand (up i) 7=.inf (.x i 0) ∧ strand (slope i) (up j)=.aff (.x i 0) 0 j ∧
    strand 0 (up j)=.aff (.y 0) 0 j := by decide +kernel
theorem classify (s r : F) (n : s≠r) (v : Ln) (e : raiseL s (unit s) v=raiseL r (unit r) v) :
    v=top ∨ v=pole ∨ ∃ i, (grid l q).line i=v := by
  have f : ∀ a b, (grid l q).line (num a b)=strand a b := by
    intro a b;unfold grid;dsimp only;rw [fstNum,sndNum]
  cases v with
  | inf d =>
    cases d with
    | z => exact .inl rfl
    | y j =>
      simp [raiseL,twist] at e
      have := distinctMul _ _ _ n e;subst j
      exact .inr (.inr ⟨num 7 7,(f 7 7).trans (by decide)⟩)
    | x i j =>
      simp [raiseL,twist] at e
      have := distinctMul _ _ _ n e;subst j
      exact .inr (.inr ⟨_,(f (up i) 7).trans (tags i 0).1⟩)
  | aff d u v =>
    cases d with
    | z =>
      simp [raiseL,twist,last] at e
      have := distinctMul _ _ _ n e.1;subst u
      have := distinctMul _ _ _ n e.2;subst v
      exact .inr (.inl rfl)
    | x i j =>
      simp [raiseL,twist,last] at e
      have := distinctMul _ _ _ (unitNe s r n) e.1;subst j
      have := distinctMul _ _ _ n e.2;subst u
      exact .inr (.inr ⟨_,(f (slope i) (up v)).trans (tags i v).2.1⟩)
    | y j =>
      simp [raiseL,twist,last] at e
      have := distinctMul _ _ _ (unitNe s r n) e.1;subst j
      have := distinctMul _ _ _ n e.2;subst u
      exact .inr (.inr ⟨_,(f 0 (up v)).trans (tags 0 v).2.2⟩)
variable {A : Matrix Ln}
theorem closure (h : (pg l q).Full A) (s r : F) (hs : s≠0) (hr : r≠0) (n : s≠r)
    (e : (axial l q s hs).pull A=(axial l q r hr).pull A)
    (w : Pt) (x : raiseP s (unit s) w=w) (y : raiseP r (unit r) w=w) :
    (grid l q).Closed ((axial l q s hs).pull A) w := by
  intro i v edge incv
  let u := (grid l q).line i
  have u1 : (axial l q s hs).line.go u=u := (stationary s (fst i) (snd i)).1
  have u2 : (axial l q r hr).line.go u=u := (stationary r (fst i) (snd i)).1
  have e2 := edge;rw [e] at e2
  change A ((axial l q s hs).line.go u) _=1 at edge
  change A ((axial l q r hr).line.go u) _=1 at e2
  rw [u1] at edge;rw [u2] at e2
  have c1 := (axial l q s hs).preserve v w
  have c2 := (axial l q r hr).preserve v w
  rw [show (axial l q s hs).point.go w=w from x,incv] at c1
  rw [show (axial l q r hr).point.go w=w from y,incv] at c2
  have same := h.unique _ _ _ edge e2 _ c1 c2
  have d : ∀ z, inc v z=1 → inc u z=0 :=
    ((axial l q s hs).transport h).avoid u v (by unfold Motion.pull;rw [u1];exact edge)
  rcases classify l q s r n v same with a|a|a
  · subst v;have g := d (.inf (ray (fst i))) (axes _ 0).1
    change inc (strand (fst i) (snd i)) _=0 at g
    rw [(labels i i).1,show eqI (om i) (om i)=1 from if_pos rfl] at g;contradiction
  · subst v;have g := d (axis (snd i)) (axes 0 _).2
    change inc (strand (fst i) (snd i)) _=0 at g
    rw [(labels i i).2,show eqI (ht i) (ht i)=1 from if_pos rfl] at g;contradiction
  · exact a
theorem free (h : (pg l q).Full A) (s r : F) (hs : s≠0) (hr : r≠0)
    (e : (axial l q s hs).pull A=(axial l q r hr).pull A) : s=r := by
  apply Classical.byContradiction;intro n
  apply (grid l q).obstruct ((axial l q s hs).transport h)
  · intro i;exact closure l q h s r hs hr n e _ (stationary s (fst i) 0).2.1
      (stationary r (fst i) 0).2.1
  · intro i;exact closure l q h s r hs hr n e _ (stationary s 0 (snd i)).2.2
      (stationary r 0 (snd i)).2.2
#print axioms free
def std : Slot := ⟨0,0,0,1,by decide⟩
def nz (n : Fin 6) : F := ⟨n.val+1,by omega⟩
theorem nonzero (n : Fin 6) : nz n≠0 := by
  intro e;have t := congrArg Fin.val e
  change n.val+1=0 at t;omega
def six (a : (chart l q).Fibre std) (i : Fin 6) : (chart l q).Fibre std :=
  let m := axial l q (nz i) (nonzero i)
  ⟨⟨m.pull a.val.val,m.transport a.val.property⟩,by
    have u := a.property
    simp only [Chart.Pins,chart,pencil,std,origin,dx,dy] at u
    change (chart l q).Pins (m.pull a.val.val) std
    simpa only [Chart.Pins,chart,pencil,std,Motion.pull,m,axial,raiseL,origin,twist,
      zz,last,dx,dy] using u⟩
theorem sixInj (a : (chart l q).Fibre std) (i j : Fin 6)
    (e : six l q a i=six l q a j) : i=j := by
  have x := congrArg (fun v : (chart l q).Fibre std => v.val.val) e
  have z := free l q a.val.property _ _ (nonzero i) (nonzero j) x
  have t := congrArg Fin.val z
  change i.val+1=j.val+1 at t;omega
def family (a : Chart.Sol (pg l q)) (t : Slot) (i : Fin 6) : Chart.Sol (pg l q) :=
  (chart l q).decode std (t,six l q ((chart l q).encode std a).2 i)
theorem familyPins (a : Chart.Sol (pg l q)) (t : Slot) (i : Fin 6) :
    (chart l q).Pins (family l q a t i).val t :=
  (chart l q).decoded std _
theorem familyInj (a : Chart.Sol (pg l q)) (t u : Slot) (i j : Fin 6)
    (e : family l q a t i=family l q a u j) : t=u ∧ i=j := by
  have z := congrArg ((chart l q).encode std) e
  unfold family at z;rw [Chart.restore,Chart.restore] at z
  have r := Prod.mk.inj z
  exact ⟨r.1,sixInj l q _ _ _ r.2⟩
theorem many (a : Chart.Sol (pg l q)) :
    ∃ f : Fin 2058 → Fin 6 → Chart.Sol (pg l q),
      (∀ t i, (chart l q).Pins (f t i).val (Chart.entry t)) ∧
      ∀ t u i j, f t i=f u j → t=u ∧ i=j := by
  refine ⟨fun t i => family l q a (Chart.entry t) i,fun t i => familyPins l q a _ i,?_⟩
  intro t u i j e
  obtain ⟨z,w⟩ := familyInj l q a _ _ _ _ e
  have v := congrArg Chart.number z
  rw [Chart.entryId,Chart.entryId] at v;exact ⟨v,w⟩
theorem vary (a : Chart.Sol (pg l q)) (b c : F) :
    ∃ B D : Chart.Sol (pg l q),
      B.val origin (.aff dx b c)=1 ∧ D.val origin (.aff dx b c)=0 := by
  let e := if b=0 then (1 : F) else 0
  have d : b≠e := by unfold e;split <;> simp_all
  let t := Chart.cell b c 0
  let u := Chart.cell e c 0
  refine ⟨family l q a t 0,family l q a u 0,(familyPins l q a t 0).1,?_⟩
  apply ((family l q a u 0).property.bitA _ _).resolve_right
  intro h;apply d
  exact ((chart l q).X.one (family l q a u 0).property b c e c h (familyPins l q a u 0).1).1
theorem escape (h : (pg l q).Full A) :
    ∃ i v, A ((grid l q).line i) v=1 ∧ (∀ j, (grid l q).line j≠v) ∧
      ∃ j, inc v ((grid l q).row j)=1 ∨ inc v ((grid l q).col j)=1 := by
  apply Classical.byContradiction;intro no
  apply (grid l q).obstruct h
  · intro j i v e g;apply Classical.byContradiction;intro n
    exact no ⟨i,v,e,fun k t => n ⟨k,t⟩,j,.inl g⟩
  · intro j i v e g;apply Classical.byContradiction;intro n
    exact no ⟨i,v,e,fun k t => n ⟨k,t⟩,j,.inr g⟩
#print axioms many
#print axioms vary
#print axioms escape
/- The specified cut of Paper 231, using the plane at infinity. -/
def code (i : Nat) : Dir :=
  if h : i<49 then .x ⟨i/7,by omega⟩ ⟨i%7,by omega⟩
  else if g : i<56 then .y ⟨i-49,by omega⟩ else .z
def score (v : Ln) (L : List Nat) := S L (fun i => inc v (.inf (code i)))
def colour (v : Ln) : Nat :=
  if score v [1,2,4,6,10,11,12,14]≠0 then 1
  else if score v [16,17,18,20,23,28,34,39]≠0 then 2
  else if score v [40,43,44,46,48,51,52,55]≠0 then 3 else 0
theorem observed : colour origin≠0 ∧ ∀ b c : F, colour (.aff dx b c)=0 ∧
    colour (.aff dy b c)=0 := by decide +kernel
def crossFixed (p : Boundary Ln Pt) :=
  ∀ a b : Chart.Sol p, ∀ i j, colour i≠colour j → a.val i j=b.val i j
theorem crossIff : crossFixed (pg l q) ↔ ¬ Nonempty (Chart.Sol (pg l q)) := by
  constructor
  · intro f n
    obtain ⟨a⟩ := n
    obtain ⟨b,d,h,t⟩ := vary l q a 0 0
    have r := f b d origin (.aff dx 0 0) (by rw [(observed.2 0 0).1];exact observed.1)
    omega
  · intro n a;exact False.elim (n ⟨a⟩)
#print axioms observed
#print axioms crossIff
end Space
end
end Residue
