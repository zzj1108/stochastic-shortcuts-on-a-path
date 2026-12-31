import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace S868
structure Table (X : Type) where
  s : X → X
  j : X → X
  sj : ∀ a, s (j a) = a
  js : ∀ a, j (s a) = a
  nf : ∀ a, s a ≠ a
  E : X → X → X → Prop
  ab : ∀ a b, (∃ c, E a b c) ↔ a≠b ∧ s a≠b
  ac : ∀ a c, (∃ b, E a b c) ↔ a≠c ∧ s a≠c
  bc : ∀ b c, (∃ a, E a b c) ↔ b≠c ∧ s c≠b
  ua : ∀ {a b c d}, E a b c → E d b c → a=d
  ub : ∀ {a b c d}, E a b c → E a d c → b=d
  uc : ∀ {a b c d}, E a b c → E a b d → c=d

namespace Table
variable {X : Type} (T : Table X)
theorem inj {a b : X} (e : T.s a=T.s b) : a=b := by
  have h := congrArg T.j e;rwa [T.js,T.js] at h
theorem ji {a b : X} (e : T.j a=T.j b) : a=b := by
  have h := congrArg T.s e;rwa [T.sj,T.sj] at h
theorem abE {a b c : X} (p : T.E a b c) : a≠b ∧ T.s a≠b := (T.ab _ _).mp (Exists.intro _ p)
theorem acE {a b c : X} (p : T.E a b c) : a≠c ∧ T.s a≠c := (T.ac _ _).mp (Exists.intro _ p)
theorem bcE {a b c : X} (p : T.E a b c) : b≠c ∧ T.s c≠b := (T.bc _ _).mp (Exists.intro _ p)

def Lpair (a b c : X) := T.E a b c ∧ T.E (T.j b) (T.s a) c
def Hpair (a b c : X) := T.E a b c ∧ T.E a c b
def Vpair (a b c : X) := T.E a b c ∧ T.E c b a

-- Two paths to the same ordered pair (j z, s z).
def leftArm (z k : X) := T.Lpair k z (T.s z) ∧ T.Hpair (T.j z) (T.s k) (T.s z)
def rightArm (z b : X) := T.Lpair z b (T.j z) ∧ T.Vpair (T.j b) (T.s z) (T.j z)
def four (z k : X) := T.leftArm z k ∧ ∃ b, T.rightArm z b
def tailPair (z b : X) := T.Hpair z b (T.j z) ∧ T.Vpair z (T.j z) b
def six (z k : X) :=
  T.leftArm z k ∧ ∃ b, T.rightArm z b ∧ T.tailPair z b

theorem seed {z : X} (n : T.s (T.s z) ≠ z) : ∃ k, T.E k z (T.s z) :=
  (T.bc _ _).mpr ⟨Ne.symm (T.nf z), n⟩
theorem join {z k b : X} (l : T.leftArm z k) (r : T.rightArm z b) :
    T.s (T.s k) = b :=
  (congrArg T.s (T.uc l.2.2 r.2.2)).trans (T.sj b)
theorem right {z k : X} (q : T.four z k) : T.rightArm z (T.s (T.s k)) := by
  obtain ⟨l,b,r⟩ := q
  rw [T.join l r];exact r
theorem shift {z k : X} (q : T.six z k) : T.E (T.s (T.s k)) (T.j z) z := by
  obtain ⟨l,b,r,t⟩ := q
  rw [T.join l r];exact t.2.2
def sq (a : X) := T.s (T.s a)
def pow4 (a : X) := T.sq (T.sq a)
def pow8 (a : X) := T.pow4 (T.pow4 a)
def cycle4 (a : X) := T.pow4 a = a ∧ T.sq a ≠ a
def cycle8 (a : X) := T.pow8 a = a ∧ T.pow4 a ≠ a
def on4 (a d : X) := d=a ∨ d=T.s a ∨ d=T.sq a ∨ d=T.s (T.sq a)
def closed4 (a k : X) :=
  T.cycle4 a ∧ T.six a k ∧ T.six (T.j a) (T.sq k) ∧
  T.six (T.j (T.j a)) (T.pow4 k) ∧
  T.six (T.j (T.j (T.j a))) (T.sq (T.pow4 k))
theorem orbit {z k : X} (q : T.closed4 z k) : T.pow8 k=k := by
  obtain ⟨h,e,_,_,t⟩ := q
  have p := T.shift t
  have m := congrArg (fun a => T.j (T.j (T.j a))) h.1
  simp only [pow4,sq,T.js] at m
  rw [← m,T.js] at p
  exact T.ua p e.1.1.1
theorem avoid {z k : X} (q : T.closed4 z k) : ¬ T.on4 z k := by
  have e := q.2.1.1.1.1
  rintro (r|r|r|r)
  · exact (T.abE e).1 r
  · exact (T.acE e).1 r
  · exact (T.acE (T.shift q.2.1)).1 ((congrArg T.sq r).trans q.1.1)
  · exact (T.abE e).2 ((congrArg T.s r).trans q.1.1)

theorem rotate {z k : X} (q : T.closed4 z k) : T.closed4 (T.j z) (T.sq k) := by
  have a := T.orbit q
  obtain ⟨⟨p,n⟩,e,f,g,h⟩ := q
  have m := congrArg (fun b => T.j (T.j (T.j (T.j b)))) p
  simp only [pow4,sq,T.js] at m
  refine ⟨⟨?_,?_⟩,f,g,h,?_⟩
  · have y := congrArg T.j p
    simp only [pow4,sq,T.js,T.sj] at y ⊢
    exact y
  · intro b
    apply n
    have y := congrArg T.s b
    simp only [sq,T.sj] at y
    exact y
  · rw [← m];change T.six z (T.pow8 k);rw [a];exact e

theorem prev3 {a : X} (p : T.pow4 a = a) : T.s (T.sq a)=T.j a := by
  have y := congrArg T.j p
  simp only [pow4,sq,T.js] at y;exact y
theorem prev2 {a : X} (p : T.pow4 a = a) : T.j (T.j a)=T.sq a := by
  rw [← T.prev3 p,T.js]
theorem prevNext {a : X} (p : T.pow4 a = a) :
    T.j (T.j (T.j a))=T.s a := by rw [T.prev2 p,sq,T.js]


-- A symmetric set of three labels supplies three H pairs.
def full (a b c : X) := T.Hpair a b c ∧ T.Hpair b a c ∧ T.Hpair c a b
theorem unpack {a k : X} (r : T.six a k) :
    T.E (T.s k) (T.s a) (T.j a) ∧ T.E a (T.sq k) (T.j a) ∧
    T.E a (T.j a) (T.sq k) := by
  obtain ⟨l,b,f,g⟩ := r
  have e := T.join l f
  subst b
  have h := f.2.1
  rw [T.js] at h
  exact ⟨h,g.1⟩

-- At origin a the opposite labels a and s²a acquire the third label j k.
theorem triangle {a k : X} (q : T.closed4 a k) (p : T.cycle4 k) :
    T.full a (T.sq a) (T.j k) := by
  have b := q.2.2.1
  have d := q.2.2.2.2
  rw [T.prevNext q.1.1,p.1] at d
  have m := b.1.2
  have n := d.1.2
  have l := (T.unpack b).1
  have r := (T.unpack d).1
  rw [T.sj,T.prev2 q.1.1,T.prev3 p.1] at m l
  rw [T.js,T.prev3 p.1] at n r
  exact ⟨⟨n.2,n.1⟩,⟨m.2,m.1⟩,l,r⟩
theorem both {a k : X} (q : T.closed4 a k) (p : T.cycle4 k) :
    T.full a (T.sq a) (T.j k) ∧ T.full (T.j a) (T.s a) (T.s k) := by
  have g : T.cycle4 (T.sq k) :=
    ⟨congrArg T.sq p.1,fun e => p.2 (T.inj (T.inj e))⟩
  have h := T.triangle (T.rotate q) g
  have eq : ∀ u, T.sq (T.j u)=T.s u := by intro u;unfold sq;rw [T.sj]
  have f : T.j (T.sq k)=T.s k := T.js _
  rw [eq,f] at h
  exact ⟨T.triangle q p,h⟩
theorem extra {a k : X} (q : T.closed4 a k) (p : T.cycle4 k) :
    T.Hpair (T.s a) k a ∧ T.Hpair (T.j a) k (T.sq a) ∧
    T.Hpair a (T.sq k) (T.j a) ∧ T.Hpair (T.sq a) (T.sq k) (T.s a) := by
  have y := q.1.1
  obtain ⟨_,h,b,c,d⟩ := q
  rw [p.1,T.prev2 y] at c
  rw [T.prevNext y,p.1] at d
  have u := (T.unpack b).2
  have v := (T.unpack c).2
  have w := (T.unpack d).2
  change T.Hpair _ (T.pow4 k) _ at u w
  change T.Hpair _ _ (T.j (T.s (T.s a))) at v
  rw [p.1,T.prev2 y] at u
  rw [p.1,T.js] at w
  rw [T.js] at v
  exact ⟨w,u,(T.unpack h).2,v⟩

def frozen (r : X) :=
  T.cycle4 r ∧ T.E (T.s r) (T.j r) r ∧ T.E (T.j r) (T.s r) (T.sq r)
theorem blockFirst {r k : X} (q : T.frozen r) : ¬ T.leftArm r k := by
  intro h
  exact (T.acE h.1.1).1 (T.inj (T.uc h.2.2 q.2.2))
theorem blockNext {r k : X} (q : T.frozen r) : ¬ T.Lpair k (T.s r) (T.sq r) := by
  intro e
  have y := T.ua e.1 q.2.2
  have h := e.2
  rw [y,T.js,T.sj] at h
  exact (T.abE h).1 rfl
theorem flip {r : X} (q : T.frozen r) : T.frozen (T.sq r) := by
  obtain ⟨⟨m,n⟩,e,g⟩ := q
  have f : T.j (T.sq r) = T.s r := T.js _
  refine ⟨⟨congrArg T.sq m,fun h => n (T.inj (T.inj h))⟩,?_⟩
  rw [f,T.prev3 m]
  change T.E _ _ _ ∧ T.E _ _ (T.pow4 r)
  rw [m];exact ⟨g,e⟩
theorem noTwo {r z k : X} (q : T.frozen r) (e : T.on4 r z) : ¬T.leftArm z k := by
  rcases e with y|y|y|y <;> subst z
  · exact T.blockFirst q
  · exact fun h => T.blockNext q h.1
  · exact T.blockFirst (T.flip q)
  · exact fun h => T.blockNext (T.flip q) h.1

end Table
structure Host (V : Type) where
  A : V → V → Prop
  sym : ∀ {a b}, A a b → A b a
  loop : ∀ {a}, ¬A a a
  tri : ∀ {a b c}, A a b → A a c → ¬A b c
  uniq : ∀ {a b c d}, a≠b → A a c → A b c → A a d → A b d → c=d
  mu : V → V → V
  meet : ∀ {a b}, a≠b → ¬ A a b → A a (mu a b) ∧ A b (mu a b)

structure Flag (V : Type) extends Host V where
  i : V
  x : V
  u : V
  v : V
  ix : A i x
  xu : A x u
  xv : A x v
  iu : i≠u
  iv : i≠v
  uv : u≠v

variable {V : Type}
namespace Flag
variable (G : Flag V)
def Row := {a : V // G.A G.i a ∧ a≠G.x}
def col (a : V) := G.A G.x a ∧ G.i≠a
def cell (d : V) (r : G.Row) := G.A r.val d ∧ d≠G.i
def atRow (a : V) (r : G.Row) := G.mu a r.val
def U := G.atRow G.u
def W := G.atRow G.v

theorem first : G.col G.u := ⟨G.xu,G.iu⟩
theorem second : G.col G.v := ⟨G.xv,G.iv⟩
theorem apart {a : V} (p : G.col a) : ¬G.A G.i a :=
  G.tri (G.sym G.ix) p.1
theorem diffRow {a : V} (p : G.col a) (r : G.Row) : a≠r.val :=
  fun e => G.apart p (e.symm ▸ r.property.1)
theorem position {a : V} (p : G.col a) (r : G.Row) :
    G.A a (G.atRow a r) ∧ G.cell (G.atRow a r) r := by
  have na : ¬G.A a r.val := fun h => r.property.2
    (G.uniq p.2 r.property.1 h G.ix (G.sym p.1))
  obtain ⟨l,b⟩ := G.meet (G.diffRow p r) na
  exact ⟨l,b,fun e => G.apart p (G.sym (e ▸ l))⟩
theorem name {a d : V} (p : G.col a) {r : G.Row} (f : G.cell d r) (ad : G.A a d) :
    d=G.atRow a r :=
  G.uniq (G.diffRow p r) ad f.1 (G.position p r).1 (G.position p r).2.1

theorem outside {d : V} {r : G.Row} (f : G.cell d r) :
    d≠G.x ∧ ¬G.A G.i d ∧ ¬G.A G.x d := by
  have hi := G.sym r.property.1
  exact ⟨fun e => G.tri r.property.1 G.ix (e ▸ f.1),
    G.tri hi f.1,fun k => r.property.2 (G.uniq (Ne.symm f.2)
      r.property.1 (G.sym f.1) G.ix (G.sym k))⟩
theorem rowUnique {d : V} {z t : G.Row} (e : G.cell d z) (f : G.cell d t) :
    z=t := Subtype.ext (G.uniq (Ne.symm e.2) z.property.1 (G.sym e.1)
                                      t.property.1 (G.sym f.1))
theorem nextRow {d : V} {z : G.Row} (e : G.cell d z) (t : G.Row) (ne : z≠t) :
    ∃ b, G.cell b t ∧ G.A d b := by
  have nd : d≠t.val := fun h => (G.outside e).2.1 (h.symm ▸ t.property.1)
  have na : ¬G.A d t.val := fun h => ne (G.rowUnique e ⟨G.sym h,e.2⟩)
  obtain ⟨a,b⟩ := G.meet nd na
  exact ⟨_,⟨b,fun h => (G.outside e).2.1 (G.sym (h ▸ a))⟩,a⟩
theorem meetRow {d a : V} {z : G.Row} (e : G.cell d z) (p : G.col a)
    (na : ¬G.A a d) : ∃ r : G.Row, G.A (G.atRow a r) d := by
  obtain ⟨l,b⟩ := G.meet (a:=a) (b:=d)
    (fun h => (G.outside e).2.2 (h ▸ p.1)) na
  let k := G.mu a d
  have ni : k≠G.i := fun h => G.apart p (G.sym (h ▸ l))
  have nk : ¬G.A G.i k := fun h => (G.outside e).2.2
    ((G.uniq p.2 h l G.ix (G.sym p.1) : k=G.x) ▸ G.sym b)
  obtain ⟨m,n⟩ := G.meet (Ne.symm ni) nk
  have diff : G.mu G.i k≠G.x := by
    intro h
    exact G.tri l (G.sym p.1) (h ▸ n)
  let r : G.Row := ⟨_,m,diff⟩
  have h := G.name p (r:=r) (d:=k) ⟨G.sym n,ni⟩ l
  exact ⟨r,h ▸ G.sym b⟩

theorem Wcell (r : G.Row) : G.cell (G.W r) r := (G.position G.second r).2
theorem Ucell (r : G.Row) : G.cell (G.U r) r := (G.position G.first r).2
theorem Wu (r : G.Row) : ¬G.A G.u (G.W r) := by
  intro h
  have f := (G.position G.second r).1
  exact (G.outside (G.Wcell r)).1 (G.uniq G.uv h f (G.sym G.xu) (G.sym G.xv))
theorem Uv (r : G.Row) : ¬G.A G.v (G.U r) := by
  intro h
  exact (G.outside (G.Ucell r)).1
    (G.uniq G.uv (G.position G.first r).1 h (G.sym G.xu) (G.sym G.xv))
theorem inCol {a d : V} {j : G.Row} (p : G.col a) (e : G.cell d j)
    {z t : G.Row} (u : G.A (G.atRow a z) d) (v : G.A (G.atRow a t) d) : z=t := by
  have h := G.uniq (a:=a) (b:=d) (fun h => (G.outside e).2.2 (h ▸ p.1))
    (G.position p z).1 (G.sym u) (G.position p t).1 (G.sym v)
  exact G.rowUnique ((G.position p z).2) (h.symm ▸ (G.position p t).2)
theorem inRow {d a b : V} {j : G.Row} (f : G.cell d j)
    {z : G.Row} (e : G.cell a z) (g : G.cell b z)
    (da : G.A d a) (db : G.A d b) : a=b :=
  G.uniq (a:=d) (b:=z.val) (fun h => (G.outside f).2.1 (h.symm ▸ z.property.1))
    da e.1 db g.1

noncomputable def sigma (r : G.Row) : G.Row :=
  Classical.choose (G.meetRow (G.Wcell r) G.first (G.Wu r))
noncomputable def back (r : G.Row) : G.Row :=
  Classical.choose (G.meetRow (G.Ucell r) G.second (G.Uv r))
theorem sigmaEdge (r : G.Row) : G.A (G.U (G.sigma r)) (G.W r) :=
  Classical.choose_spec (G.meetRow (G.Wcell r) G.first (G.Wu r))
theorem backEdge (r : G.Row) : G.A (G.W (G.back r)) (G.U r) :=
  Classical.choose_spec (G.meetRow (G.Ucell r) G.second (G.Uv r))
theorem exactEdge (r t : G.Row) : G.A (G.W r) (G.U t) ↔ G.sigma r=t := by
  constructor
  · intro h
    exact G.inCol G.first (G.Wcell r) (G.sigmaEdge r) (G.sym h)
  · intro e;subst t;exact G.sym (G.sigmaEdge r)
theorem backSigma (r : G.Row) : G.back (G.sigma r)=r :=
  G.inCol G.second (G.Ucell _) (G.backEdge _) (G.sym (G.sigmaEdge r))
theorem sigmaBack (r : G.Row) : G.sigma (G.back r)=r :=
  (G.exactEdge _ _).mp (G.backEdge r)
theorem noFix (r : G.Row) : G.sigma r≠r := by
  intro e
  exact G.tri (G.Wcell r).1 (G.Ucell r).1 ((G.exactEdge r r).mpr e)

-- The only omitted directed pair with source z goes to back z.
def step (r z t : G.Row) : Prop :=
  ∃ d, G.cell d t ∧ G.A (G.U z) d ∧ G.A (G.W r) d
def live (r z : G.Row) : Prop := z≠r ∧ G.sigma r≠z

theorem ends {r z t : G.Row} (s : G.step r z t) :
    z≠t ∧ G.live r z ∧ G.live r t := by
  obtain ⟨d,f,a,b⟩ := s
  refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro e;subst t;exact G.tri (G.Ucell z).1 f.1 a
  · intro e;subst z
    have h := G.inRow f (G.Ucell r) (G.Wcell r) (G.sym a) (G.sym b)
    exact G.Wu r (h ▸ (G.position G.first r).1)
  · exact fun e => G.tri (G.sym b) (G.sym a) ((G.exactEdge _ _).mpr e)
  · intro e;subst t;exact G.tri (G.Wcell r).1 f.1 b
  · intro e
    have h := G.inRow (G.Wcell r) f (G.Ucell t) b ((G.exactEdge _ _).mpr e)
    exact G.tri (G.position G.first z).1 (G.position G.first t).1 ((show G.A (G.U z) (G.U t) from h ▸ a))
theorem next {r z : G.Row} (h : G.live r z) : ∃ t, G.step r z t := by
  have ne : G.W r ≠ G.U z := fun e => G.Wu r (e.symm ▸ (G.position G.first z).1)
  obtain ⟨a,b⟩ := G.meet ne (fun v => h.2 ((G.exactEdge _ _).mp v))
  let d := G.mu (G.W r) (G.U z)
  have nd : d≠G.i := fun e => (G.outside (G.Wcell r)).2.1 (G.sym (e ▸ a))
  have na : ¬G.A G.i d := by
    intro y
    have k := G.rowUnique (G.Wcell r) (t:=⟨d,y,by
      intro eq;exact (G.outside (G.Wcell r)).2.2 (eq ▸ G.sym a)⟩) ⟨G.sym a,(G.Wcell r).2⟩
    have e : r.val=d := congrArg Subtype.val k
    exact h.1 (G.rowUnique (G.Ucell z) (t:=r) ⟨e.symm ▸ G.sym b,(G.Ucell z).2⟩)
  obtain ⟨m,n⟩ := G.meet (Ne.symm nd) na
  have diff : G.mu G.i d≠G.x := by
    intro y
    have eq := G.uniq (a:=G.x) (b:=G.W r) (Ne.symm (G.outside (G.Wcell r)).1)
      (G.sym (y ▸ n)) a G.xv (G.sym (G.position G.second r).1)
    exact G.Uv z (eq ▸ G.sym b)
  exact ⟨⟨_,m,diff⟩,d,⟨G.sym n,nd⟩,b,a⟩
theorem previous {r t : G.Row} (h : G.live r t) : ∃ z, G.step r z t := by
  obtain ⟨d,f,b⟩ := G.nextRow (G.Wcell r) t (Ne.symm h.1)
  have na : ¬G.A G.u d := fun a => h.2 ((G.exactEdge _ _).mp
    ((show d=G.U t from G.name G.first f a) ▸ b))
  obtain ⟨z,a⟩ := G.meetRow f G.first na
  exact ⟨z,d,f,a,b⟩
theorem stepUnique {r z t w : G.Row} (h : G.step r z t) (j : G.step r z w) :
    t=w := by
  obtain ⟨d,f,a,b⟩ := h
  obtain ⟨e,g,c,k⟩ := j
  have ne : G.W r ≠ G.U z := fun u => G.Wu r (u.symm ▸ (G.position G.first z).1)
  have eq := G.uniq ne b a k c
  subst e;exact G.rowUnique f g
theorem prevUnique {r z t w : G.Row} (h : G.step r z t) (j : G.step r w t) :
    z=w := by
  obtain ⟨d,f,a,b⟩ := h
  obtain ⟨e,g,c,k⟩ := j
  have eq := G.inRow (G.Wcell r) f g b k
  subst e;exact G.inCol G.first f a c
theorem labelUnique {r s z t : G.Row} (h : G.step r z t) (j : G.step s z t) :
    r=s := by
  obtain ⟨d,f,a,b⟩ := h
  obtain ⟨e,g,c,k⟩ := j
  have eq := G.inRow (G.Ucell z) f g a c
  subst e;exact G.inCol G.second f b k

theorem cover (z t : G.Row) :
    (∃ r, G.step r z t) ↔ z≠t ∧ G.sigma t≠z := by
  constructor
  · rintro ⟨r,h⟩
    refine ⟨(G.ends h).1,?_⟩
    obtain ⟨d,f,a,b⟩ := h
    intro e
    have eq := G.inRow (G.Ucell z) f (G.Wcell t) a (G.sym ((G.exactEdge _ _).mpr e))
    have v : G.A G.v (G.W t) := (G.position G.second t).1
    exact G.tri (G.position G.second r).1 v (eq ▸ b)
  · rintro ⟨ne,n⟩
    obtain ⟨d,f,a⟩ := G.nextRow (G.Ucell z) t ne
    have na : ¬G.A G.v d := fun w => n ((G.exactEdge _ _).mp
      (G.sym ((show d=G.W t from G.name G.second f w) ▸ a)))
    obtain ⟨r,b⟩ := G.meetRow f G.second na
    exact ⟨r,d,f,a,b⟩


-- A Petersen graph with the first vertex as root. The three pairs
-- of opposite children form a hexagon in order a c f b d e.
def Petersen (i x r t a b c d e f : V) :=
  [i,x,r,t,a,b,c,d,e,f].Nodup ∧ G.A i x ∧ G.A i r ∧ G.A i t ∧
  G.A x a ∧ G.A x b ∧ G.A r c ∧ G.A r d ∧ G.A t e ∧ G.A t f ∧
  G.A a c ∧ G.A c f ∧ G.A f b ∧ G.A b d ∧ G.A d e ∧ G.A e a
def vertices (r t : G.Row) :=
  [G.i,G.x,r.val,t.val,G.u,G.v,G.U r,G.W r,G.U t,G.W t]
def support (r : G.Row) : V → Prop := fun a => a ∈ G.vertices r (G.sigma r)
def CopySet (S : V → Prop) :=
  ∃ i x r t a b c d e f, G.Petersen i x r t a b c d e f ∧
    S=(fun v => v ∈ [i,x,r,t,a,b,c,d,e,f])

theorem lower (r : G.Row) : G.U r≠G.W r := by
  intro h;exact G.Wu r (h ▸ (G.position G.first r).1)
theorem disjoint {a b : V} {r t : G.Row} (p : G.cell a r) (q : G.cell b t)
    (n : r≠t) : a≠b := fun e => n (G.rowUnique p (e.symm ▸ q))
theorem level {a b : V} (p : G.A G.i a) (q : ¬G.A G.i b) : a≠b :=
  fun e => q (e ▸ p)
theorem deep {a b : V} {r : G.Row} (p : G.col a) (q : G.cell b r) : a≠b :=
  fun e => (G.outside q).2.2 (e ▸ p.1)
theorem distinctTen {r t : G.Row} (n : r≠t) : (G.vertices r t).Nodup := by
  have m : r.val≠t.val := fun e => n (Subtype.ext e)
  have f : ∀ {a : V}, G.A G.i a → G.i≠a :=
    fun h e => G.loop (e ▸ h)
  simp only [vertices,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,
    not_or,List.nodup_nil,and_true]
  exact ⟨⟨f G.ix,
     f r.property.1,
     f t.property.1,
     G.iu,
     G.iv,
     Ne.symm (G.Ucell r).2,
     Ne.symm (G.Wcell r).2,
     Ne.symm (G.Ucell t).2,
     Ne.symm (G.Wcell t).2⟩,
    ⟨Ne.symm r.property.2,
     Ne.symm t.property.2,
     G.level G.ix (G.apart G.first),
     G.level G.ix (G.apart G.second),
     G.level G.ix (G.outside (G.Ucell r)).2.1,
     G.level G.ix (G.outside (G.Wcell r)).2.1,
     G.level G.ix (G.outside (G.Ucell t)).2.1,
     G.level G.ix (G.outside (G.Wcell t)).2.1⟩,
    ⟨m,
     G.level r.property.1 (G.apart G.first),
     G.level r.property.1 (G.apart G.second),
     G.level r.property.1 (G.outside (G.Ucell r)).2.1,
     G.level r.property.1 (G.outside (G.Wcell r)).2.1,
     G.level r.property.1 (G.outside (G.Ucell t)).2.1,
     G.level r.property.1 (G.outside (G.Wcell t)).2.1⟩,
    ⟨G.level t.property.1 (G.apart G.first),
     G.level t.property.1 (G.apart G.second),
     G.level t.property.1 (G.outside (G.Ucell r)).2.1,
     G.level t.property.1 (G.outside (G.Wcell r)).2.1,
     G.level t.property.1 (G.outside (G.Ucell t)).2.1,
     G.level t.property.1 (G.outside (G.Wcell t)).2.1⟩,
    ⟨G.uv,
     G.deep G.first (G.Ucell r),
     G.deep G.first (G.Wcell r),
     G.deep G.first (G.Ucell t),
     G.deep G.first (G.Wcell t)⟩,
    ⟨G.deep G.second (G.Ucell r),
     G.deep G.second (G.Wcell r),
     G.deep G.second (G.Ucell t),
     G.deep G.second (G.Wcell t)⟩,
    ⟨G.lower r,
     G.disjoint (G.Ucell r) (G.Ucell t) n,
     G.disjoint (G.Ucell r) (G.Wcell t) n⟩,
    ⟨G.disjoint (G.Wcell r) (G.Ucell t) n,
     G.disjoint (G.Wcell r) (G.Wcell t) n⟩, G.lower t, id⟩
theorem embedding {r t : G.Row} (p : G.sigma r=t) (q : G.sigma t=r) :
    G.Petersen G.i G.x r.val t.val G.u G.v (G.U r) (G.W r) (G.U t) (G.W t) :=
  ⟨G.distinctTen (fun e => G.noFix r (p.trans e.symm)),G.ix,r.property.1,t.property.1,
   G.xu,G.xv,(G.Ucell r).1,(G.Wcell r).1,(G.Ucell t).1,(G.Wcell t).1,
   (G.position G.first r).1,G.sym ((G.exactEdge _ _).mpr q),
   G.sym (G.position G.second t).1,(G.position G.second r).1,
   (G.exactEdge _ _).mpr p,G.sym (G.position G.first t).1⟩

-- The host produces the three projections without any assumption on anchors.
noncomputable def triple : Table G.Row where
  s := G.sigma
  j := G.back
  sj := G.sigmaBack
  js := G.backSigma
  nf := G.noFix
  E := G.step
  ab _ _ := ⟨fun ⟨_,h⟩ => ⟨Ne.symm (G.ends h).2.1.1,(G.ends h).2.1.2⟩,
    fun h => G.next ⟨Ne.symm h.1,h.2⟩⟩
  ac _ _ := ⟨fun ⟨_,h⟩ => ⟨Ne.symm (G.ends h).2.2.1,(G.ends h).2.2.2⟩,
    fun h => G.previous ⟨Ne.symm h.1,h.2⟩⟩
  bc := G.cover
  ua := G.labelUnique
  ub := G.prevUnique
  uc := G.stepUnique


-- A fourth branch, and the parent of a triple witness in that branch.
def external (D : V) := G.col D ∧ G.u≠D ∧ G.v≠D
def stamp (a b c : G.Row) (D : V) :=
  G.external D ∧ ∃ d, G.cell d c ∧ G.A (G.U b) d ∧ G.A (G.W a) d ∧ G.A D d
theorem parent {a b c : G.Row} (e : G.step a b c) : ∃ D, G.stamp a b c D := by
  obtain ⟨d,f,g,h⟩ := e
  obtain ⟨j,k⟩ := G.meet (Ne.symm (G.outside f).1) (G.outside f).2.2
  refine ⟨_,⟨⟨j,fun y => (G.outside f).2.1 (G.sym (y.symm ▸ k))⟩,?_,?_⟩,d,f,g,h,G.sym k⟩
  · intro y
    exact G.tri (G.sym (G.position G.first b).1) g (G.sym (y.symm ▸ k))
  · intro y
    exact G.tri (G.sym (G.position G.second a).1) h (G.sym (y.symm ▸ k))
theorem forget {a b c : G.Row} {D : V} (p : G.stamp a b c D) : G.step a b c := by
  obtain ⟨_,d,f,g,h,_⟩ := p
  exact ⟨d,f,g,h⟩
theorem onlyParent {a r b c : G.Row} {D F : V}
    (p : G.stamp a b c D) (q : G.stamp r b c F) : a=r ∧ D=F := by
  refine ⟨G.labelUnique (G.forget p) (G.forget q),?_⟩
  obtain ⟨u,d,f,g,_,j⟩ := p
  obtain ⟨v,e,h,k,_,l⟩ := q
  have y := G.inRow (G.Ucell b) f h g k
  subst e
  exact G.uniq (Ne.symm (G.outside f).1) u.1.1 (G.sym j) v.1.1 (G.sym l)

theorem realized {k : G.Row} (q : G.sigma (G.sigma k)=k) :
    G.CopySet (G.support k) :=
  ⟨_,_,_,_,_,_,_,_,_,_,G.embedding (r:=k) rfl q,rfl⟩
-- The new centre is i. Its root is a and its branch parents are b,c.
def across (a b c : G.Row) (ab : a≠b) (ac : a≠c) (bc : b≠c) : Flag V where
  toHost := G.toHost
  i := a.val
  x := G.i
  u := b.val
  v := c.val
  ix := G.sym a.property.1
  xu := b.property.1
  xv := c.property.1
  iu := fun e => ab (Subtype.ext e)
  iv := fun e => ac (Subtype.ext e)
  uv := fun e => bc (Subtype.ext e)

def pairMark (r : G.Row) (u v X : V) :=
  G.A (G.W (G.sigma r)) u ∧ G.A (G.U (G.back r)) u ∧ G.A r.val u ∧
  G.A (G.W (G.back r)) v ∧ G.A (G.U (G.sigma r)) v ∧
  G.A (G.sigma (G.sigma r)).val v ∧ G.A X u ∧ G.A X v ∧
  G.A G.x X ∧ u≠v

theorem uniquePair {r : G.Row} {u v X m n Y : V}
    (p : G.pairMark r u v X) (q : G.pairMark r m n Y) :
    u=m ∧ v=n ∧ X=Y := by
  obtain ⟨f,_,g,h,_,k,a,b,_,j⟩ := p
  obtain ⟨l,_,t,w,_,s,c,d,_,_⟩ := q
  have diff : ∀ (z y : G.Row), G.W z ≠ y.val := by
    intro z y e
    exact (G.outside (G.Wcell z)).2.1 (e.symm ▸ y.property.1)
  have u1 := G.uniq (diff _ _) f g l t
  have v1 := G.uniq (diff _ _) h k w s
  subst m;subst n
  exact ⟨rfl,rfl,G.uniq j (G.sym a) (G.sym b) (G.sym c) (G.sym d)⟩

-- The row formula can be checked with any witnesses of the six triples.
theorem crossing (a b c : G.Row) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (q : G.triple.full a b c) :
    let F := G.across a b c ab ac bc
    ∃ r : F.Row, r.val=G.U a ∧ (F.sigma (F.sigma r)).val=G.W a ∧
      F.triple.frozen r ∧ F.pairMark r G.u G.v G.x := by
  let F := G.across a b c ab ac bc
  have x1 : ∀ (z : G.Row), F.A z.val (G.U z) := fun z => (G.Ucell z).1
  have x2 : ∀ (z : G.Row), F.A z.val (G.W z) := fun z => (G.Wcell z).1
  let r : F.Row := ⟨G.U a,G.Ucell a⟩
  let w : F.Row := ⟨G.W a,G.Wcell a⟩
  obtain ⟨⟨⟨dab,fab,gab,hab⟩,⟨dac,fac,gac,hac⟩⟩,
    ⟨⟨dba,fba,gba,hba⟩,⟨dbc,fbc,gbc,hbc⟩⟩,
    ⟨dca,fca,gca,hca⟩,⟨dcb,fcb,gcb,hcb⟩⟩ := q
  let t : F.Row := ⟨dbc,fbc⟩
  let z : F.Row := ⟨dcb,fcb⟩
  have wr : dba=F.W r := F.name F.second ⟨gba,by
    intro y;exact (G.outside fba).2.1 (y.symm ▸ a.property.1)⟩ fba.1
  have ur : dca=F.U r := F.name F.first ⟨gca,by
    intro y;exact (G.outside fca).2.1 (y.symm ▸ a.property.1)⟩ fca.1
  have wt : G.U c=F.W t := F.name F.second ⟨G.sym gbc,by
    intro y;exact (G.outside (G.Ucell c)).2.1 (y.symm ▸ a.property.1)⟩ (x1 c)
  have ut : G.W b=F.U t := F.name F.first ⟨G.sym hbc,by
    intro y;exact (G.outside (G.Wcell b)).2.1 (y.symm ▸ a.property.1)⟩ (x2 b)
  have ww : dab=F.W w := F.name F.second ⟨hab,by
    intro y;exact (G.outside fab).2.1 (y.symm ▸ a.property.1)⟩ fab.1
  have uw : dac=F.U w := F.name F.first ⟨hac,by
    intro y;exact (G.outside fac).2.1 (y.symm ▸ a.property.1)⟩ fac.1
  have wz : G.W c=F.W z := F.name F.second ⟨G.sym hcb,by
    intro y;exact (G.outside (G.Wcell c)).2.1 (y.symm ▸ a.property.1)⟩ (x2 c)
  have uz : G.U b=F.U z := F.name F.first ⟨G.sym gcb,by
    intro y;exact (G.outside (G.Ucell b)).2.1 (y.symm ▸ a.property.1)⟩ (x1 b)
  have rt : F.sigma r=t := (F.exactEdge r t).mp (by rw [← wr,← ut];exact G.sym hba)
  have tw : F.sigma t=w := (F.exactEdge t w).mp (by rw [← wt,← uw];exact gac)
  have wz' : F.sigma w=z := (F.exactEdge w z).mp (by rw [← ww,← uz];exact G.sym gab)
  have zr : F.sigma z=r := (F.exactEdge z r).mp (by rw [← wz,← ur];exact hca)
  have rz : F.back r=z := (congrArg F.back zr.symm).trans (F.backSigma _)
  have u1 : ∀ y, F.A (G.U y) G.u := fun y => G.sym (G.position G.first y).1
  have v1 : ∀ y, F.A (G.W y) G.v := fun y => G.sym (G.position G.second y).1
  refine ⟨r,rfl,by rw [rt,tw],?_,?_⟩
  · change (F.sigma (F.sigma (F.sigma (F.sigma r)))=r ∧ F.sigma (F.sigma r)≠r) ∧
      F.step (F.sigma r) (F.back r) r ∧ F.step (F.back r) (F.sigma r) (F.sigma (F.sigma r))
    rw [rt,tw,wz',zr,rz]
    refine ⟨⟨rfl,fun e => G.Wu a ((show G.U a=G.W a from congrArg Subtype.val e.symm) ▸ (G.position G.first a).1)⟩,?_,?_⟩
    · unfold step;rw [← wt,← uz]
      exact ⟨G.u,⟨u1 a,G.diffRow G.first a⟩,u1 b,u1 c⟩
    · unfold step;rw [← wz,← ut]
      exact ⟨G.v,⟨v1 a,G.diffRow G.second a⟩,v1 b,v1 c⟩
  · unfold pairMark;rw [rt,tw,rz,← wt,← uz,← wz,← ut]
    exact ⟨u1 c,u1 b,u1 a,v1 c,v1 b,v1 a,G.xu,G.xv,G.ix,G.uv⟩

-- The consequence is about a real adjacent claw and all four of its starts.
def stopped (a b c : G.Row) :=
  ∃ (ab : a≠b) (ac : a≠c) (bc : b≠c),
   let F := G.across a b c ab ac bc
   ∃ r : F.Row, F.triple.cycle4 r ∧ F.pairMark r G.u G.v G.x ∧
     ∀ z k, F.triple.on4 r z → ¬ F.triple.leftArm z k
theorem stopOfFull {a b c : G.Row} (h : G.triple.full a b c) : G.stopped a b c := by
  have f := h.1.1
  have d := (G.triple.abE f).1
  have g := (G.triple.acE f).1
  have e := (G.triple.bcE f).1
  obtain ⟨r,_,_,m,b⟩ := G.crossing a b c d g e h
  exact ⟨d,g,e,r,m.1,b,fun _ _ n => (G.across a _ c d g e).triple.noTwo m n⟩

theorem emit {a k : G.Row} (q : G.triple.closed4 a k) (p : G.triple.cycle4 k) :
    G.stopped a (G.triple.sq a) (G.back k) ∧
    G.stopped (G.back a) (G.sigma a) (G.sigma k) :=
  ⟨G.stopOfFull (G.triple.both q p).1,G.stopOfFull (G.triple.both q p).2⟩

theorem sameColumn {p q r t u v : G.Row} {D : V}
    (f : G.stamp p q r D) (g : G.stamp t u v D)
    (e : p=t ∨ q=u ∨ r=v) : (p,q,r)=(t,u,v) := by
  obtain ⟨a,d,h,i,j,m⟩ := f
  obtain ⟨_,w,b,c,k,l⟩ := g
  have y : d=w := by
    rcases e with y|y|y
    · subst t;exact G.uniq (G.deep a.1 (G.Wcell p)) m j l k
    · subst u;exact G.uniq (G.deep a.1 (G.Ucell q)) m i l c
    · subst v;exact G.uniq (G.diffRow a.1 r) m h.1 l b.1
  subst w
  rw [G.inCol G.second h j k,G.inCol G.first h i c,G.rowUnique h b]

abbrev Entry := G.Row × G.Row × G.Row
def owned (D : V) (w : G.Entry) := G.stamp w.1 w.2.1 w.2.2 D

theorem uniqueProjection (D : V) (L : List G.Entry) (n : L.Nodup)
    (h : ∀ w ∈ L, G.owned D w) (f : G.Entry → G.Row)
    (p : ∀ u v, f u=f v → u.1=v.1 ∨ u.2.1=v.2.1 ∨ u.2.2=v.2.2) :
    (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons w t ih =>
    have a := List.nodup_cons.mp n
    refine List.nodup_cons.mpr ⟨?_,ih a.2 (fun z j => h z (List.mem_cons_of_mem _ j))⟩
    intro l
    obtain ⟨v,m,e⟩ := List.mem_map.mp l
    have eq : v=w := G.sameColumn (h v (List.mem_cons_of_mem _ m)) (h w (by simp)) (p v w e)
    exact a.1 (eq ▸ m)

theorem sumBound {Y : Type} (f : Y → Nat) (L U : List Y) (n : L.Nodup)
    (m : U.Nodup) (h : ∀ w ∈ L, w ∈ U) :
    L.length ≤ U.length ∧ (L.length=U.length → (L.map f).sum=(U.map f).sum) := by
  classical
  induction L generalizing U with
  | nil =>
    cases U <;> simp
  | cons z t ih =>
    have a := List.nodup_cons.mp n
    have y := h z (by simp)
    have b := ih (U.erase z) a.2 (m.erase z) (by
      intro v l;exact m.mem_erase_iff.mpr
        ⟨fun e => a.1 (e ▸ l),h v (List.mem_cons_of_mem _ l)⟩)
    have inc : U.length=(U.erase z).length+1 := by
      have pos := List.length_pos_of_mem y
      rw [List.length_erase_of_mem y];omega
    have s : ∀ B : List Y, z ∈ B →
        (B.map f).sum=f z+((B.erase z).map f).sum := by
      intro B
      induction B with
      | nil => simp
      | cons v w step =>
        intro j
        by_cases e : v=z
        · subst v;simp
        · have l := step ((List.mem_cons.mp j).resolve_left (Ne.symm e))
          rw [List.erase_cons_tail (by simp [e]),List.map_cons,List.sum_cons,l,
            List.map_cons,List.sum_cons]
          omega
    rw [List.length_cons]
    exact ⟨by omega,fun he => by
      rw [List.map_cons,List.sum_cons,b.2 (by omega),s U y]⟩

theorem phaseSum (f : G.Row → Nat) (L : List G.Entry)
    (h : ∀ w ∈ L, (f w.1 + f w.2.1 + f w.2.2)%4=1) :
    ((L.map (fun w => f w.1)).sum + (L.map (fun w => f w.2.1)).sum +
      (L.map (fun w => f w.2.2)).sum)%4=L.length%4 := by
  induction L with
  | nil => rfl
  | cons u t ih =>
    have a := h u (by simp)
    have b := ih (fun w j => h w (List.mem_cons_of_mem _ j))
    simp only [List.map_cons,List.length_cons,List.sum_cons]
    omega

-- U enumerates the rows of the ring. Each full set of four phases sums to six.
theorem oddLoad (D : V) (f : G.Row → Nat) (m : Nat) (U : List G.Row)
    (u : U.Nodup) (s : U.length=4*m) (w : (U.map f).sum=6*m)
    (odd : m%2=1) (L : List G.Entry) (n : L.Nodup)
    (o : ∀ e ∈ L, G.owned D e)
    (inside : ∀ e ∈ L, e.1 ∈ U ∧ e.2.1 ∈ U ∧ e.2.2 ∈ U)
    (phase : ∀ e ∈ L, (f e.1 + f e.2.1 + f e.2.2)%4=1) : L.length<4*m := by
  have a := sumBound f _ U (G.uniqueProjection D L n o (fun e => e.1)
    (fun _ _ p => .inl p)) u (by
      intro x g;obtain ⟨e,b,rfl⟩ := List.mem_map.mp g;exact (inside e b).1)
  have b := sumBound f _ U (G.uniqueProjection D L n o (fun e => e.2.1)
    (fun _ _ p => .inr (.inl p))) u (by
      intro x g;obtain ⟨e,b,rfl⟩ := List.mem_map.mp g;exact (inside e b).2.1)
  have c := sumBound f _ U (G.uniqueProjection D L n o (fun e => e.2.2)
    (fun _ _ p => .inr (.inr p))) u (by
      intro x g;obtain ⟨e,b,rfl⟩ := List.mem_map.mp g;exact (inside e b).2.2)
  simp only [List.length_map,List.map_map,Function.comp_def] at a b c
  have z := G.phaseSum f L phase
  by_cases eq : L.length=U.length
  · rw [a.2 eq,b.2 eq,c.2 eq,w] at z
    omega
  · omega

-- If the neighbours rule out the stalled output, the remaining
-- target period must be two unless period eight occurs.
theorem localCopy {a k : G.Row} (q : G.triple.closed4 a k)
    (noEight : ¬G.triple.cycle8 k)
    (neighbour : ¬ G.stopped a (G.triple.sq a) (G.back k)) :
    G.CopySet (G.support k) := by
  by_cases p : G.triple.pow4 k=k
  · by_cases n : G.triple.sq k=k
    · exact G.realized n
    · exact False.elim (neighbour (G.emit q ⟨p,n⟩).1)
  · exact False.elim (noEight ⟨G.triple.orbit q,p⟩)

theorem seven (m : Nat) (positive : 0<m) (loads : List Nat)
    (total : loads.sum=24*m) (each : ∀ x ∈ loads, x<4*m) :
    7 ≤ loads.length := by
  have cap : ∀ L : List Nat, (∀ x ∈ L, x<4*m) → L.sum ≤ L.length*(4*m-1) := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih =>
      intro h
      have j := h a (by simp)
      have b := ih (fun z e => h z (List.mem_cons_of_mem _ e))
      rw [List.length_cons,List.sum_cons,Nat.succ_mul]
      omega
  have y := cap loads each
  by_cases n : 7 ≤ loads.length
  · exact n
  · have b := Nat.mul_le_mul_right (4*m-1) (show loads.length ≤ 6 by omega)
    omega

theorem counts (F B M R : Nat) (incoming : 6*F≤2*B) (disjoint : F+B≤M)
    (budget : 10*R≤1540) : 3*F≤B ∧ 4*F≤M ∧ R≤154 := by omega

end Flag
namespace Witness
abbrev Triple := Nat × Nat × Nat
def block : List Triple := [(0,2,7),(0,3,6),(0,6,3),(0,7,2),(1,0,4),(1,3,5),(1,4,0),(1,5,3),(2,0,7),(2,1,6),(2,6,1),(2,7,0),(3,1,5),(3,2,4),(3,4,2),(3,5,1),(4,0,1),(4,2,3),(5,1,3),(5,3,1),(6,1,2),(6,3,0),(7,0,2),(7,2,0)]
def examples : List Triple := [
  (3,7,69141425595721175251368624010918272532601507924486220653620553633),
  (4,6,322532618304082386715446647548245773215342826128870309538552115163068108279584081233748),
  (5,7,1541905314873341328793734976100030806997736875913435601117758523946805353875687405132130640749455015249373089),
  (6,6,2340244855531915507691334750706361702940408458956397740302971868809644895264967801876090986396284112636488830191703584454354279068),
  (7,7,34385637547250515258440537645668326548504654364724512225255397860171144799688917580697466377864252092740570454233700991465452300360251595211137185146785),
  (8,6,50498470136560042796531626428977173095304059261940866660250723712574390519551743062809974904231355783642428131159635473728894251404333111979524596384363082488739196180023124),
  (9,7,766825341430261241271724167541203991754127837530962651444656637138912016279747031653460169546663956145468400011200025198679722055208314717913833483834544357289955045011179992619488132893169084321),
  (10,7,1906855416314252266174157516191063727966483604018370250797986403751737786672660371651240600290764507930657758517991660501999918813635634914007531154405251974754733060483819089091003637310066586091013771221530848716705),
  (11,7,17100776551012504099854847142103223092391955896896659429984560855336647524072268372233251630387227834503406220157317181218446327919460936640443627447421872463493520631192928927826646767675409096358971290260784354508691572553114592952379297),
  (12,6,25954903951021946926178329322247031621557182805237226321873664834777674382169478563368255366296588560275925658447648586316301985205907010575229202139132573508310049597837859075591751001959174626830469190615340448530258137450009070944113110176299136958240791196),
  (13,7,381360060561137170618991895031876856417416511921884425041463389652925156907397535526889921031459980476994021472561564210282445053593023288791803773051413349671575798950808482737151341008932042930865635918761843174182246241089362647138043153913586315128609294137686427787630759569313),
  (14,7,948323507006935008061286289900110908944110492296206360069695912662302852486563057197535238960301001707135198374740302741948702933105375758435524678369691819370368178677395541060745793620267386099402537857967516623909256623724740349389175278900151057910583032709447852950276964777093281335165400879654817)]
def phase (t : Triple) := (t.1+t.2.1+t.2.2)%4 == 1

-- Allocate one bit for each (coordinate class, label, external branch).
def bit (m i j v c : Nat) := 1 <<< ((j*(4*m)+(4*i+v)%(4*m))*7+c)
def line (m i c : Nat) (t : Triple) : Nat :=
  bit m i 0 t.1 c + bit m i 1 t.2.1 c + bit m i 2 t.2.2 c
def load (m i bound : Nat) : List Triple → Nat → Nat → Bool
  | [], _, _ => true
  | t::ts, n, mask =>
    let c := n%8
    let h := line m i c t
    c < bound && (mask &&& h)==0 && load m i bound ts (n >>> 3) (mask ||| h)
-- An internal check and a separate check at each successive boundary.
-- In a ring of at least three groups, other blocks have disjoint row sets.
def two (m b word i : Nat) :=
  let w := word >>> (72*i)
  let v := word >>> (72*((i+1)%m))
  let rec aux (ts : List Triple) (num mask : Nat) :=
    match ts with
    | [] => load m ((i+1)%m) b block v mask
    | t::ps =>
      let c := num%8
      let h := line m i c t
      c < b && (mask &&& h)==0 && aux ps (num >>> 3) (mask ||| h)
  aux block w 0
def verify (p : Triple) :=
  let m := p.1
  let b := p.2.1
  b == (if [4,6,8,12].contains m then 6 else 7) &&
    (List.range m).all (two m b p.2.2)
theorem residues : block.all phase = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
theorem templates : (examples.map Prod.fst = (List.range 12).map (· + 3)) ∧
    examples.all verify = true := by decide +kernel

-- 66 reduced states, 84 transitions. Python constructs the graph.
def states : List Triple := [(4, 2, 0),(4, 2, 0),(4, 2, 3),(4, 2, 1),(6, 3, 0),(6, 0, 0),(6, 3, 2),(6, 3, 1),(6, 0, 2),(6, 0, 4),(4, 0, 0),(6, 3, 2),(6, 3, 4),(4, 0, 2),(4, 0, 2),(6, 3, 3),(6, 3, 5),(4, 0, 3),(4, 0, 3),(6, 3, 3),(6, 3, 2),(4, 0, 1),(6, 3, 3),(6, 0, 0),(6, 0, 1),(6, 3, 1),(6, 3, 0),(6, 0, 0),(6, 3, 2),(4, 0, 1),(4, 0, 1),(6, 0, 5),(6, 3, 5),(4, 2, 0),(6, 0, 1),(6, 0, 3),(6, 3, 1),(6, 3, 0),(6, 3, 5),(6, 0, 5),(4, 2, 0),(4, 2, 1),(4, 2, 1),(4, 2, 0),(4, 2, 0),(6, 3, 4),(6, 0, 4),(6, 0, 5),(6, 3, 2),(6, 3, 1),(6, 0, 4),(4, 0, 0),(4, 2, 1),(4, 2, 3),(4, 0, 1),(6, 3, 5),(6, 0, 2),(6, 0, 3),(6, 3, 3),(6, 3, 2),(6, 0, 2),(6, 3, 4),(6, 3, 3),(6, 3, 4),(6, 0, 1),(6, 0, 3)]
def edges : List (Nat × Nat × List Nat) := [
  (0,2,[0, 2, 1, 4, 5, 3]),
  (1,3,[0, 2, 1, 4, 3, 5]),
  (2,0,[0, 2, 1, 4, 3, 5]),
  (3,1,[0, 2, 1, 4, 5, 3]),
  (4,25,[3, 0, 2, 5, 1, 4]),
  (5,24,[3, 0, 2, 5, 1, 4]),
  (6,15,[0, 5, 2, 1, 4, 3]),
  (6,58,[4, 0, 1, 2, 3, 5]),
  (7,48,[2, 0, 1, 3, 4, 5]),
  (7,16,[0, 5, 1, 3, 2, 4]),
  (8,57,[4, 0, 1, 2, 3, 5]),
  (9,47,[2, 0, 1, 3, 4, 5]),
  (10,54,[1, 0, 3, 4, 2, 5]),
  (10,54,[4, 3, 0, 1, 5, 2]),
  (10,21,[3, 5, 0, 1, 4, 2]),
  (10,21,[0, 2, 3, 4, 1, 5]),
  (11,58,[1, 2, 4, 0, 3, 5]),
  (11,15,[2, 5, 0, 4, 1, 3]),
  (12,59,[1, 4, 5, 0, 2, 3]),
  (13,18,[0, 1, 3, 4, 2, 5]),
  (14,17,[0, 2, 3, 5, 1, 4]),
  (15,25,[0, 2, 4, 1, 3, 5]),
  (16,26,[0, 4, 5, 1, 2, 3]),
  (17,51,[2, 1, 4, 5, 0, 3]),
  (17,10,[1, 4, 5, 0, 2, 3]),
  (18,51,[2, 4, 1, 5, 0, 3]),
  (18,10,[4, 1, 5, 0, 2, 3]),
  (19,7,[4, 1, 2, 3, 0, 5]),
  (20,37,[5, 4, 2, 3, 0, 1]),
  (21,14,[2, 4, 0, 3, 1, 5]),
  (22,36,[2, 1, 0, 3, 4, 5]),
  (23,64,[2, 1, 0, 3, 4, 5]),
  (24,8,[1, 2, 0, 3, 4, 5]),
  (25,6,[1, 2, 0, 3, 4, 5]),
  (25,20,[1, 3, 2, 5, 0, 4]),
  (26,61,[2, 1, 0, 3, 4, 5]),
  (26,63,[2, 3, 1, 5, 0, 4]),
  (27,34,[1, 2, 0, 3, 4, 5]),
  (28,19,[4, 2, 0, 5, 1, 3]),
  (28,4,[4, 2, 0, 1, 5, 3]),
  (29,14,[1, 2, 3, 0, 5, 4]),
  (30,13,[1, 2, 4, 0, 5, 3]),
  (31,27,[3, 0, 2, 5, 1, 4]),
  (32,22,[3, 2, 0, 5, 1, 4]),
  (33,41,[3, 0, 4, 2, 1, 5]),
  (34,60,[4, 0, 1, 2, 3, 5]),
  (35,50,[2, 0, 1, 3, 4, 5]),
  (36,11,[1, 0, 2, 5, 4, 3]),
  (36,55,[4, 1, 0, 2, 3, 5]),
  (37,45,[2, 1, 0, 3, 4, 5]),
  (37,12,[1, 0, 5, 3, 2, 4]),
  (38,26,[3, 2, 1, 5, 0, 4]),
  (39,23,[3, 2, 1, 5, 0, 4]),
  (40,42,[4, 2, 1, 0, 5, 3]),
  (41,33,[1, 4, 0, 3, 2, 5]),
  (42,40,[0, 2, 1, 5, 3, 4]),
  (43,53,[0, 3, 1, 4, 2, 5]),
  (44,52,[3, 2, 0, 4, 1, 5]),
  (45,32,[2, 0, 1, 4, 5, 3]),
  (46,39,[0, 2, 1, 4, 5, 3]),
  (47,5,[1, 0, 2, 4, 5, 3]),
  (48,4,[1, 0, 2, 4, 5, 3]),
  (48,19,[1, 0, 2, 5, 4, 3]),
  (49,38,[0, 2, 1, 4, 5, 3]),
  (49,28,[0, 2, 1, 5, 4, 3]),
  (50,31,[1, 0, 2, 4, 5, 3]),
  (51,29,[2, 1, 0, 4, 3, 5]),
  (51,29,[0, 4, 2, 1, 5, 3]),
  (51,30,[2, 1, 0, 5, 4, 3]),
  (51,30,[0, 4, 2, 3, 1, 5]),
  (52,44,[2, 4, 1, 3, 0, 5]),
  (53,43,[1, 2, 4, 0, 3, 5]),
  (54,13,[2, 0, 1, 3, 5, 4]),
  (55,37,[2, 1, 0, 4, 3, 5]),
  (56,65,[2, 1, 0, 4, 3, 5]),
  (57,9,[1, 2, 0, 4, 3, 5]),
  (58,7,[1, 2, 0, 4, 3, 5]),
  (59,62,[2, 1, 0, 4, 3, 5]),
  (60,35,[1, 2, 0, 4, 3, 5]),
  (61,59,[4, 1, 0, 2, 3, 5]),
  (62,49,[2, 1, 0, 3, 4, 5]),
  (63,32,[5, 2, 4, 0, 1, 3]),
  (64,56,[4, 1, 0, 2, 3, 5]),
  (65,46,[2, 1, 0, 3, 4, 5])]
def inv : List Nat → Nat
 | [] => 0
 | a::l => (l.filter (· < a)).length + inv l
def checkEdge (e : Nat × Nat × List Nat) :=
 let (i,j,h) := e
 let (r,b,t) := states[i]?.getD (0,0,0)
 let (q,c,u) := states[j]?.getD (0,0,0)
 (r==4 || r==6) && (b==0 || 2*b==r) && r==q && b==c &&
   h.length==6 && (List.range 6).all (fun k => h.contains k) &&
   (t + 1 + b * (inv h % 2)) % r == u % r
set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem edgeCheck : edges.all checkEdge = true := by decide +kernel

theorem balance (z a b c d : Nat) (p : z+2*a=12) (q : a+2*b=12)
    (h : b+2*c=12) (g : c+2*d=12) : z=4 := by omega

-- A closed walk with even total sign increment, at either period.
inductive Walk (r b : Nat) : Nat → Nat → Nat → Nat → Prop
  | nil (u : Nat) : Walk r b u u 0 0
  | step {u v w e n k : Nat} (edge : (u+1+b*e)%r = v%r)
      (rest : Walk r b v w n k) : Walk r b u w (n+1) (e+k)

theorem sum4 {u v n k : Nat} (b : Nat) (l : Walk 4 b u v n k) :
    (u+n+b*k)%4=v%4 := by
  induction l with
  | nil => simp
  | step edge _ ih => rw [Nat.mul_add];omega
theorem sum6 {u v n k : Nat} (b : Nat) (l : Walk 6 b u v n k) :
    (u+n+b*k)%6=v%6 := by
  induction l with
  | nil => simp
  | step edge _ ih => rw [Nat.mul_add];omega
theorem period {u n k r b : Nat} (l : Walk r b u u n k)
    (size : r=4 ∨ r=6) (coef : b=0 ∨ 2*b=r) (even : k%2=0) :
    n%4=0 ∨ n%6=0 := by
  rcases size with y|y <;> subst r
  · have h := sum4 b l
    have z : b=0 ∨ b=2 := by omega
    rcases z with rfl|rfl <;> omega
  · have h := sum6 b l
    have z : b=0 ∨ b=3 := by omega
    rcases z with rfl|rfl <;> omega
end Witness

end S868

#print axioms S868.Table.inj
#print axioms S868.Table.ji
#print axioms S868.Table.abE
#print axioms S868.Table.acE
#print axioms S868.Table.bcE
#print axioms S868.Table.seed
#print axioms S868.Table.join
#print axioms S868.Table.right
#print axioms S868.Table.shift
#print axioms S868.Table.orbit
#print axioms S868.Table.avoid
#print axioms S868.Table.rotate
#print axioms S868.Table.prev3
#print axioms S868.Table.prev2
#print axioms S868.Table.prevNext
#print axioms S868.Table.unpack
#print axioms S868.Table.triangle
#print axioms S868.Table.both
#print axioms S868.Table.extra
#print axioms S868.Table.blockFirst
#print axioms S868.Table.blockNext
#print axioms S868.Table.flip
#print axioms S868.Table.noTwo
#print axioms S868.Flag.first
#print axioms S868.Flag.second
#print axioms S868.Flag.apart
#print axioms S868.Flag.diffRow
#print axioms S868.Flag.position
#print axioms S868.Flag.name
#print axioms S868.Flag.outside
#print axioms S868.Flag.rowUnique
#print axioms S868.Flag.nextRow
#print axioms S868.Flag.meetRow
#print axioms S868.Flag.Wcell
#print axioms S868.Flag.Ucell
#print axioms S868.Flag.Wu
#print axioms S868.Flag.Uv
#print axioms S868.Flag.inCol
#print axioms S868.Flag.inRow
#print axioms S868.Flag.sigmaEdge
#print axioms S868.Flag.backEdge
#print axioms S868.Flag.exactEdge
#print axioms S868.Flag.backSigma
#print axioms S868.Flag.sigmaBack
#print axioms S868.Flag.noFix
#print axioms S868.Flag.ends
#print axioms S868.Flag.next
#print axioms S868.Flag.previous
#print axioms S868.Flag.stepUnique
#print axioms S868.Flag.prevUnique
#print axioms S868.Flag.labelUnique
#print axioms S868.Flag.cover
#print axioms S868.Flag.lower
#print axioms S868.Flag.disjoint
#print axioms S868.Flag.level
#print axioms S868.Flag.deep
#print axioms S868.Flag.distinctTen
#print axioms S868.Flag.embedding
#print axioms S868.Flag.parent
#print axioms S868.Flag.forget
#print axioms S868.Flag.onlyParent
#print axioms S868.Flag.realized
#print axioms S868.Flag.uniquePair
#print axioms S868.Flag.crossing
#print axioms S868.Flag.stopOfFull
#print axioms S868.Flag.emit
#print axioms S868.Flag.sameColumn
#print axioms S868.Flag.uniqueProjection
#print axioms S868.Flag.sumBound
#print axioms S868.Flag.phaseSum
#print axioms S868.Flag.oddLoad
#print axioms S868.Flag.localCopy
#print axioms S868.Flag.seven
#print axioms S868.Flag.counts
#print axioms S868.Witness.residues
#print axioms S868.Witness.templates
#print axioms S868.Witness.edgeCheck
#print axioms S868.Witness.balance
#print axioms S868.Witness.sum4
#print axioms S868.Witness.sum6
#print axioms S868.Witness.period
