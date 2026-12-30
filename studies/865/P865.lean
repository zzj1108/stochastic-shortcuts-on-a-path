import Std
set_option autoImplicit false
set_option maxHeartbeats 50000000
namespace S865

-- Geometry at an oriented edge ix. No assumption about existence is made.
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

-- An unmatched arc cannot close in two steps in its own colour.
def long (r z t : G.Row) := G.step r z t ∧ ¬G.step r t z
theorem follow {r z t : G.Row} (w : G.long r z t) : ∃ b, G.long r t b ∧ b≠z := by
  obtain ⟨b,h⟩ := G.next (G.ends w.1).2.2
  have ne : b≠z := fun p => w.2 (p ▸ h)
  exact ⟨b,⟨h,fun q => ne (G.prevUnique q w.1)⟩,ne⟩
theorem precede {r z t : G.Row} (w : G.long r z t) : ∃ a, G.long r a z ∧ a≠t := by
  obtain ⟨a,h⟩ := G.previous (G.ends w.1).2.1
  have ne : a≠t := fun p => w.2 (p ▸ h)
  exact ⟨a,⟨h,fun q => ne (G.stepUnique q w.1)⟩,ne⟩
theorem exactTest (z : G.Row) :
    G.sigma (G.sigma z)≠z ↔ ∃ r, G.long r z (G.sigma z) := by
  constructor
  · intro n
    obtain ⟨r,h⟩ := (G.cover z _).mpr ⟨Ne.symm (G.noFix z),n⟩
    exact ⟨r,h,fun k => ((G.cover _ _).mp ⟨r,k⟩).2 rfl⟩
  · rintro ⟨r,h⟩
    exact ((G.cover _ _).mp ⟨r,h.1⟩).2

-- An observable test. Witnesses are any subset of the two-way links.
structure Seen where
  record : G.Row → G.Row → G.Row → Prop
  sound : ∀ {r z t}, record r z t → G.step r z t ∧ G.step r t z
  swap : ∀ {r z t}, record r z t → record r t z
namespace Seen
variable {G} (H : Seen G)
def residual (z t : G.Row) := z≠t ∧ ¬∃ r, H.record r z t
def free (r z : G.Row) := z≠r ∧ ¬∃ b, H.record r z b
def allowed (r z t : G.Row) := H.residual z t ∧ H.free r z ∧ H.free r t

theorem remaining {r z t : G.Row} (h : G.long r z t) : H.allowed r z t := by
  refine ⟨⟨(G.ends h.1).1,?_⟩,⟨(G.ends h.1).2.1.1,?_⟩,⟨(G.ends h.1).2.2.1,?_⟩⟩
  · rintro ⟨s,d⟩
    have e := G.labelUnique h.1 (H.sound d).1
    subst s;exact h.2 (H.sound d).2
  · rintro ⟨s,d⟩
    have e := G.stepUnique h.1 (H.sound d).1
    subst s;exact h.2 (H.sound d).2
  · rintro ⟨s,d⟩
    have e := G.prevUnique h.1 (H.sound d).2
    subst s;exact h.2 (H.sound d).1
theorem visible (z : G.Row) : H.residual z (G.sigma z) := by
  refine ⟨Ne.symm (G.noFix z),?_⟩
  rintro ⟨r,d⟩
  exact ((G.cover _ _).mp ⟨r,(H.sound d).2⟩).2 rfl
theorem absent {z t : G.Row} (p : H.residual z t)
    (n : ¬∃ r, H.allowed r z t) : G.sigma t=z ∧ G.sigma z=t := by
  have one : ¬∃ r, G.step r z t := by
    rintro ⟨r,h⟩
    apply n;refine ⟨r,p,⟨(G.ends h).2.1.1,?_⟩,⟨(G.ends h).2.2.1,?_⟩⟩
    · rintro ⟨s,d⟩;have e := G.stepUnique h (H.sound d).1
      subst s;exact p.2 ⟨r,d⟩
    · rintro ⟨s,d⟩;have e := G.prevUnique h (H.sound d).2
      subst s;exact p.2 ⟨r,H.swap d⟩
  refine ⟨Classical.byContradiction (fun h => one ((G.cover _ _).mpr ⟨p.1,h⟩)),?_⟩
  apply Classical.byContradiction;intro h
  obtain ⟨r,v⟩ := (G.cover t z).mpr ⟨Ne.symm p.1,h⟩
  exact n ⟨r,p,(H.remaining (r:=r) ⟨v,fun e => one ⟨_,e⟩⟩).2.2,
                 (H.remaining (r:=r) ⟨v,fun e => one ⟨_,e⟩⟩).2.1⟩

-- A row for which all colours fail must lie on a transposition.
def supported (z t : G.Row) := ∃ r a b, H.allowed r z t ∧ H.allowed r a z ∧
    H.allowed r t b ∧ a≠t ∧ b≠z
theorem kept {r z t : G.Row} (h : G.long r z t) : H.supported z t := by
  obtain ⟨a,u,n⟩ := G.precede h
  obtain ⟨b,v,m⟩ := G.follow h
  exact ⟨r,a,b,H.remaining h,H.remaining u,H.remaining v,n,m⟩
theorem localForce {z : G.Row} (p : ¬∃ t, H.supported z t) :
    G.sigma (G.sigma z)=z := by
  apply Classical.byContradiction;intro n
  obtain ⟨_,j⟩ := (G.exactTest z).mp n
  exact p ⟨_,H.kept j⟩

end Seen

-- A finite rank excludes every long cycle supported by the relation.
theorem escape (r : G.Row) (f : G.Row → Nat)
    (up : ∀ a z t, G.long r a z → G.long r z t → a≠t → f z < f a ∨ f z < f t)
    (seed : ∃ z t, G.long r z t) (n : Nat) :
    ∃ z t, G.long r z t ∧ n ≤ f z := by
  induction n with
  | zero =>
    obtain ⟨z,t,h⟩ := seed;exact ⟨z,t,h,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨z,t,h,k⟩ := ih
    obtain ⟨a,v,ne⟩ := G.precede h
    rcases up a z t v h ne with u|u
    · exact ⟨a,z,v,by omega⟩
    · obtain ⟨b,w,_⟩ := G.follow h
      exact ⟨t,b,w,by omega⟩

theorem noLong (r : G.Row) (f : G.Row → Nat) (cap : ∀ z, f z < 56)
    (up : ∀ a z t, G.long r a z → G.long r z t → a≠t → f z < f a ∨ f z < f t)
    {z t : G.Row} (h : G.long r z t) : False := by
  obtain ⟨v,_,_,w⟩ := G.escape r f up ⟨z,t,h⟩ 56
  exact Nat.not_le_of_lt (cap v) w

theorem forced (h : ∀ r z t, ¬G.long r z t) (z : G.Row) :
    G.sigma (G.sigma z)=z := by
  apply Classical.byContradiction;intro n
  obtain ⟨r,v⟩ := (G.exactTest z).mp n
  exact h r z _ v

structure RingOrder where
  pos : G.Row → Nat
  small : ∀ z, pos z < 56
  inj : ∀ {z t}, pos z=pos t → z=t

namespace RingOrder
variable {G} (C : RingOrder G)
def edge (a b : G.Row) : Prop := C.pos a+1=C.pos b ∨ C.pos b+1=C.pos a ∨
    C.pos a+55=C.pos b ∨ C.pos b+55=C.pos a
def dist (r a : G.Row) : Nat :=
  if C.pos r ≤ C.pos a then C.pos a - C.pos r else C.pos a + 56 - C.pos r
theorem bound (r a : G.Row) : C.dist r a < 56 := by
  have h := C.small a;have k := C.small r;unfold dist;split <;> omega
theorem distinct {r a b : G.Row} (ne : a≠b) : C.dist r a ≠ C.dist r b := by
  have m := C.small r
  have h := C.small a;have k := C.small b
  have d : C.pos a ≠ C.pos b := fun e => ne (C.inj e)
  unfold dist;split <;> split <;> omega
theorem consecutive {r a b : G.Row} (p : C.edge a b) (u : a≠r) (v : b≠r) :
    C.dist r a + 1=C.dist r b ∨ C.dist r b + 1=C.dist r a := by
  have h := C.small a;have k := C.small b;have m := C.small r
  have x : C.pos a ≠ C.pos r := fun e => u (C.inj e)
  have y : C.pos b ≠ C.pos r := fun e => v (C.inj e)
  unfold edge at p;unfold dist;split <;> split <;> omega
theorem pure (p : ∀ r z t, G.long r z t → C.edge z t) (r z t : G.Row) :
    ¬ G.long r z t := by
  apply G.noLong r (C.dist r) (C.bound r)
  intro a b c h k n
  have l := C.consecutive (p r a b h) (G.ends h.1).2.1.1 (G.ends h.1).2.2.1
  have m := C.consecutive (p r b c k) (G.ends k.1).2.1.1 (G.ends k.1).2.2.1
  have d := C.distinct (r:=r) n
  omega
theorem ringForces (H : Seen G) (p : ∀ z t, H.residual z t → C.edge z t) :
    ∀ z, G.sigma (G.sigma z)=z :=
  G.forced (C.pure fun _ z t h => p z t (H.remaining h).1)
end RingOrder


end Flag
namespace Count
variable {α β : Type}
theorem paired (s : α → α) (l : List α) (nd : l.Nodup)
    (ok : ∀ a ∈ l, s a ∈ l ∧ s a ≠ a ∧ s (s a)=a) : l.length % 2 = 0 := by
  classical
  cases l with
  | nil => rfl
  | cons x xs =>
    obtain ⟨m,k,e⟩ := ok x (by simp)
    have u := List.nodup_cons.mp nd
    have y : s x ∈ xs := (List.mem_cons.mp m).resolve_left k
    have h := List.length_erase_of_mem y
    have pos := List.length_pos_of_mem y
    have p := paired s (xs.erase (s x)) (u.2.erase _) (by
      intro a ha
      obtain ⟨f,g⟩ := u.2.mem_erase_iff.mp ha
      obtain ⟨aa,bb,cc⟩ := ok a (List.mem_cons_of_mem _ g)
      refine ⟨u.2.mem_erase_iff.mpr ⟨?_,(List.mem_cons.mp aa).resolve_left ?_⟩,bb,cc⟩
      · intro j;have z := congrArg s j;rw [cc,e] at z;exact u.1 (z ▸ g)
      · intro j;exact f (cc.symm.trans (congrArg s j)))
    rw [List.length_cons];omega
termination_by l.length
decreasing_by simp_all <;> omega

theorem same (l k : List α) (n : l.Nodup) (m : k.Nodup)
    (h : ∀ a, a ∈ l ↔ a ∈ k) : l.Perm k := by
  classical
  induction l generalizing k with
  | nil =>
    cases k with
    | nil => exact .nil
    | cons a t => exact False.elim (List.not_mem_nil ((h a).mpr (by simp)))
  | cons a l ih =>
    have u := List.nodup_cons.mp n
    refine List.cons_perm_iff_perm_erase.mpr ⟨(h a).mp (by simp),ih _ u.2 (m.erase _) ?_⟩
    intro b;rw [m.mem_erase_iff,← h,List.mem_cons]
    by_cases e : b=a
    · subst b;simp [u.1]
    · simp [e]

theorem mapND (l : List α) (f : α → β) (nd : l.Nodup)
    (one : ∀ a ∈ l, ∀ b ∈ l, f a=f b → a=b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have n := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_,ih n.2 (fun x hx y hy =>
      one x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    intro p
    obtain ⟨b,j,e⟩ := List.mem_map.mp p
    exact n.1 ((one b (List.mem_cons_of_mem _ j) a (by simp) e) ▸ j)

def mono (c : α → Bool) (p : α × α) := c p.1 == c p.2
theorem parity (c : α → Bool) (l : List (α × α)) :
    (l.countP (mono c) + l.countP (c ∘ Prod.fst) + l.countP (c ∘ Prod.snd)) % 2 =
    l.length % 2 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.countP_cons,List.length_cons, Function.comp_apply]
    have step : ∀ x y : Bool, ((l.countP (mono c) + (if (x == y) then 1 else 0)) +
      (l.countP (c ∘ Prod.fst) + (if x then 1 else 0)) + (l.countP (c ∘ Prod.snd) +
      (if y then 1 else 0))) % 2 = (l.length + 1) % 2 := by
      intro x y;cases x <;> cases y <;> simp <;> omega
    exact step (c a.1) (c a.2)
theorem evenMono (c : α → Bool) (l : List (α × α)) (n : l.length=54)
    (b : (l.map Prod.fst).Perm (l.map Prod.snd)) :
    (l.filter (mono c)).length % 2=0 := by
  have h := b.countP_eq c
  rw [List.countP_map,List.countP_map] at h
  have z := parity c l
  rw [← List.countP_eq_length_filter];omega
end Count

namespace Flag
variable (G : Flag V)
structure Rows where
  all : List G.Row
  nd : all.Nodup
  size : all.length=56
  full : ∀ z, z ∈ all

theorem listSteps (D : Rows G) (r : G.Row) :
    ∃ l : List (G.Row × G.Row), l.Nodup ∧ l.length=54 ∧
      (l.map Prod.fst).Perm (l.map Prod.snd) ∧ (∀ a b, (a,b) ∈ l ↔ G.step r a b) := by
  classical
  let L := (D.all.erase r).erase (G.sigma r)
  have n : L.Nodup := (D.nd.erase _).erase _
  have lm : ∀ a, a ∈ L ↔ G.live r a := by
    intro a;unfold L live
    rw [(D.nd.erase _).mem_erase_iff,D.nd.mem_erase_iff]
    simp [D.full,ne_comm,and_comm]
  have len : L.length=54 := by
    have m : G.sigma r ∈ D.all.erase r := D.nd.mem_erase_iff.mpr ⟨G.noFix r,D.full _⟩
    unfold L;rw [List.length_erase_of_mem m,List.length_erase_of_mem (D.full r),D.size]
  let f := fun a => if h : G.live r a then Classical.choose (G.next h) else a
  have s : ∀ a ∈ L, G.step r a (f a) := by
    intro a p;unfold f;rw [dif_pos ((lm _).mp p)]
    exact Classical.choose_spec (G.next ((lm a).mp p))
  let p := fun a => (a,f a)
  refine ⟨L.map p, Count.mapND _ _ n (fun _ _ _ _ e => congrArg Prod.fst e),
    by rw [List.length_map,len],?_,?_⟩
  · rw [List.map_map,List.map_map]
    change (L.map id).Perm (L.map f)
    rw [List.map_id]
    apply Count.same L _ n (Count.mapND L f n (by
      intro a ha b hb e;exact G.prevUnique (e ▸ s a ha) (s b hb)))
    intro a;rw [List.mem_map]
    constructor
    · intro h;obtain ⟨z,k⟩ := G.previous ((lm a).mp h)
      have m := (lm z).mpr (G.ends k).2.1
      exact ⟨z,m,G.stepUnique (s z m) k⟩
    · rintro ⟨z,h,rfl⟩;exact (lm _).mpr (G.ends (s z h)).2.2
  · intro a b;rw [List.mem_map]
    constructor
    · rintro ⟨z,h,e⟩;cases e;exact s _ h
    · intro h;have m := (lm _).mpr (G.ends h).2.1
      exact ⟨a,m,Prod.ext rfl (G.stepUnique (s a m) h)⟩

theorem cutMate (D : Rows G) (r : G.Row) (c : G.Row → Bool)
    {z t : G.Row} (w : G.long r z t) (eq : c z=c t) :
    ∃ a b, G.long r a b ∧ c a=c b ∧ (a,b)≠(z,t) ∧ (a,b)≠(t,z) := by
  classical
  obtain ⟨l,n,len,p,mem⟩ := G.listSteps D r
  let L := l.filter (Count.mono c)
  have nd : L.Nodup := n.sublist List.filter_sublist
  have m : ∀ a b, (a,b) ∈ L ↔ G.step r a b ∧ c a=c b := by
    intro a b;simp [L,Count.mono,mem]
  have u := Count.evenMono c l len p
  have v := (m z t).mpr ⟨w.1,eq⟩
  have k := List.length_pos_of_mem v
  have j := List.length_erase_of_mem v
  apply Classical.byContradiction;intro bad
  have e := Count.paired Prod.swap (L.erase (z,t)) (nd.erase _) (by
    rintro ⟨a,b⟩ h
    obtain ⟨ne,x⟩ := nd.mem_erase_iff.mp h
    obtain ⟨s,y⟩ := (m a b).mp x
    have inv : (a,b)≠(t,z) := by rintro q;cases q;exact w.2 s
    have f : G.step r b a := Classical.byContradiction fun i => bad ⟨a,b,⟨s,i⟩,y,ne,inv⟩
    exact ⟨nd.mem_erase_iff.mpr ⟨fun g => inv (congrArg Prod.swap g),(m b a).mpr ⟨f,y.symm⟩⟩,
      fun g => (G.ends s).1 (congrArg Prod.snd g),rfl⟩)
  change L.length % 2=0 at u
  omega

namespace RingOrder
variable {G} (C : RingOrder G)
def bit (z : G.Row) : Bool := C.pos z % 2 == 0
theorem different {z t : G.Row} (h : C.edge z t) : C.bit z ≠ C.bit t := by
  unfold edge at h
  intro eq
  have s : C.bit z=true ↔ C.bit t=true := by rw [eq]
  simp only [bit,beq_iff_eq] at s
  omega

-- At most one equal-parity edge per colour is enough, even if the union has many.
theorem chordPure (D : Rows G) (H : Seen G)
    (cut : ∀ r z t, H.allowed r z t → ¬C.edge z t → C.bit z=C.bit t)
    (few : ∀ r z t a b, H.allowed r z t → H.allowed r a b → C.bit z=C.bit t →
      C.bit a=C.bit b → (a,b)=(z,t) ∨ (a,b)=(t,z)) :
    ∀ r z t, ¬G.long r z t := by
  apply C.pure
  intro r z t h
  apply Classical.byContradiction;intro ne
  have s := H.remaining h
  have e := cut r z t s ne
  obtain ⟨a,b,k,v,m,n⟩ := G.cutMate D r C.bit h e
  exact (few r z t a b s (H.remaining k) e v).elim m n

theorem chordForces (D : Rows G) (H : Seen G)
    (cut : ∀ r z t, H.allowed r z t → ¬C.edge z t → C.bit z=C.bit t)
    (few : ∀ r z t a b, H.allowed r z t → H.allowed r a b → C.bit z=C.bit t →
      C.bit a=C.bit b → (a,b)=(z,t) ∨ (a,b)=(t,z)) :
    ∀ z, G.sigma (G.sigma z)=z :=
  G.forced (C.chordPure D H cut few)
end RingOrder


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
theorem recover (r t : G.Row) (h : G.support r t.val) :
    t=r ∨ t=G.sigma r := by
  have j := t.property.1
  have n : t.val≠G.i := fun e => G.loop (e ▸ j)
  simp only [support,vertices,List.mem_cons,List.not_mem_nil,or_false,n,t.property.2,
    G.level j (G.apart G.first),G.level j (G.apart G.second),
    G.level j (G.outside (G.Ucell r)).2.1,G.level j (G.outside (G.Wcell r)).2.1,
    G.level j (G.outside (G.Ucell (G.sigma r))).2.1,
    G.level j (G.outside (G.Wcell (G.sigma r))).2.1,false_or] at h
  exact h.imp Subtype.ext Subtype.ext

theorem countSplit {α : Type} (l : List α) (p q : α → Bool)
    (opp : ∀ a, q a= !(p a)) : l.countP p+l.countP q=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases b : p a=true
    · simp only [List.countP_cons,List.length_cons,opp,b];simp;omega
    · have e := Bool.eq_false_iff.mpr b
      simp only [List.countP_cons,List.length_cons,opp,e];simp;omega

theorem twentyEight (D : Rows G) (C : RingOrder G) (u : ∀ z, G.sigma (G.sigma z)=z) :
    ∃ sets : List (V → Prop), sets.Nodup ∧ sets.length=28 ∧ ∀ S ∈ sets, G.CopySet S := by
  have inj : ∀ a b, G.sigma a=G.sigma b → a=b := by
    intro a b e;have k := congrArg G.sigma e; rwa [u,u] at k
  have perm : D.all.Perm (D.all.map G.sigma) := by
    apply Count.same _ _ D.nd (Count.mapND _ _ D.nd (fun a _ b _ => inj a b))
    intro a;exact ⟨fun _ => List.mem_map.mpr ⟨_,D.full _,u a⟩,fun _ => D.full _⟩
  let p := fun a => decide (C.pos a < C.pos (G.sigma a))
  have op : ∀ a, (p ∘ G.sigma) a= !(p a) := by
    intro a;have d : C.pos (G.sigma a)≠C.pos a := fun e => G.noFix a (C.inj e)
    by_cases e : C.pos a < C.pos (G.sigma a)
    · have ne : ¬ C.pos (G.sigma a) < C.pos a := by omega
      simp [p,u,e,ne]
    · have ne : C.pos (G.sigma a) < C.pos a := by omega
      simp [p,u,e,ne]
  have w := perm.countP_eq p
  rw [List.countP_map] at w
  have k := countSplit D.all p (p ∘ G.sigma) op
  let L := D.all.filter p
  have sz : L.length=28 := by
    unfold L;rw [← List.countP_eq_length_filter];have := D.size;omega
  refine ⟨L.map G.support, Count.mapND _ _ (D.nd.sublist List.filter_sublist) ?_,
    by rw [List.length_map,sz],?_⟩
  · intro a ha b hb e
    have h : G.support b a.val := by rw [← e];simp [support,vertices]
    rcases G.recover b a h with ne|ne
    · exact ne
    · have pa := (List.mem_filter.mp ha).2
      have pb := (List.mem_filter.mp hb).2
      rw [ne] at pa
      have z := op b;rw [Function.comp_apply,pa,pb] at z;contradiction
  · intro S m;obtain ⟨r,_,rfl⟩ := List.mem_map.mp m
    exact ⟨_,_,_,_,_,_,_,_,_,_,G.embedding (r:=r) rfl (u r),rfl⟩

theorem main (D : Rows G) (C : RingOrder G) (H : Seen G)
    (cut : ∀ r z t, H.allowed r z t → ¬C.edge z t → C.bit z=C.bit t)
    (few : ∀ r z t a b, H.allowed r z t → H.allowed r a b → C.bit z=C.bit t →
      C.bit a=C.bit b → (a,b)=(z,t) ∨ (a,b)=(t,z)) :
    ∃ sets : List (V → Prop), sets.Nodup ∧ sets.length=28 ∧ ∀ S ∈ sets, G.CopySet S :=
  G.twentyEight D C (C.chordForces D H cut few)
end Flag


namespace Flag
variable (G : Flag V)

-- Fix the first child u. The second child may vary.
def owner (p a : V) := G.col a ∧ G.u≠a ∧
  (p=a ∨ ∃ r : G.Row, p=G.atRow a r)
def two (p : V) (z t : G.Row) :=
  ∃ d, G.cell d t ∧ G.A (G.U z) d ∧ G.A p d
def output (z t : G.Row) (a : V) :=
  ∃ p, G.owner p a ∧ G.two p z t ∧ G.two p t z
theorem ownerUnique {p a b : V} (h : G.owner p a) (k : G.owner p b) : a=b := by
  rcases h with ⟨c,_,l⟩
  rcases k with ⟨d,_,v⟩
  rcases l with rfl|⟨r,rfl⟩
  · rcases v with e|⟨s,e⟩
    · exact e
    · exact False.elim ((G.outside (G.position d s).2).2.2 (e ▸ c.1))
  · have w := G.position c r
    rcases v with e|⟨s,e⟩
    · exact False.elim ((G.outside w.2).2.2 (e.symm ▸ d.1))
    · exact G.uniq (Ne.symm (G.outside w.2).1) c.1 (G.sym w.1) d.1
        (G.sym (e.symm ▸ (G.position d s).1))

theorem pairUnique {z t : G.Row} (n : z≠t) {p q : V}
    (h : G.two p z t) (k : G.two p t z) (a : G.two q z t) (b : G.two q t z) :
    p=q := by
  obtain ⟨d,f,j,y⟩ := h
  obtain ⟨w,l,s,g⟩ := k
  obtain ⟨d',f',j',y'⟩ := a
  obtain ⟨w',l',s',g'⟩ := b
  have u := G.inRow (G.Ucell z) f f' j j'
  have v := G.inRow (G.Ucell t) l l' s s'
  subst d';subst w'
  exact G.uniq (G.disjoint f l (Ne.symm n)) (G.sym y) (G.sym g) (G.sym y') (G.sym g')

theorem assignment {z t : G.Row} (n : z≠t) :
    ∃ a, G.output z t a ∧ ∀ b, G.output z t b → a=b := by
  obtain ⟨d,f,j⟩ := G.nextRow (G.Ucell z) t n
  obtain ⟨w,l,s⟩ := G.nextRow (G.Ucell t) z (Ne.symm n)
  have dw : d≠w := G.disjoint f l (Ne.symm n)
  have nw : ¬G.A d w := by
    intro k
    have e := G.inRow f l (G.Ucell z) k (G.sym j)
    exact G.tri (G.position G.first t).1 (G.position G.first z).1 ((show G.A (G.U t) (G.U z) from e ▸ s))
  obtain ⟨pd,pw⟩ := G.meet dw nw
  let p := G.mu d w
  have y : G.two p z t := ⟨d,f,j,G.sym pd⟩
  have b : G.two p t z := ⟨w,l,s,G.sym pw⟩
  have ni : p≠G.i := fun h => (G.outside f).2.1 (G.sym (h ▸ pd))
  have nx : p≠G.x := fun h => (G.outside f).2.2 (G.sym (h ▸ pd))
  have far : ¬G.A G.i p := by
    intro h
    let r : G.Row := ⟨p,h,nx⟩
    exact n ((G.rowUnique l (t:=r) ⟨G.sym pw,l.2⟩).trans
      (G.rowUnique (z:=r) (d:=d) ⟨G.sym pd,f.2⟩ f))
  have nv : ∃ a, G.owner p a := by
    by_cases h : G.A G.x p
    · exact ⟨p,⟨h,Ne.symm ni⟩,fun e => G.tri (G.sym j) pd
        (show G.A (G.U z) p from e ▸ G.sym (G.position G.first z).1),Or.inl rfl⟩
    obtain ⟨m,k⟩ := G.meet (Ne.symm ni) far
    let r : G.Row := ⟨_,m,fun e => h (G.sym (e ▸ k))⟩
    have c : G.cell p r := ⟨G.sym k,ni⟩
    obtain ⟨a,o⟩ := G.meet (Ne.symm nx) h
    let v := G.mu G.x p
    have g : G.col v := ⟨a,fun e => far (G.sym (e.symm ▸ o))⟩
    have eq : p=G.atRow v r := G.name g c (G.sym o)
    have diff : G.u≠v := by
      intro e
      have up : G.A G.u p := e.symm ▸ G.sym o
      have u := G.uniq (a:=G.u) (b:=d) (fun q => (G.outside f).2.2 (q ▸ G.xu))
        up pd (G.position G.first z).1 (G.sym j)
      exact G.tri l.1 (G.Ucell z).1 (show G.A w (G.atRow G.u z) from u ▸ pw)
    exact ⟨v,g,diff,Or.inr ⟨r,eq⟩⟩
  obtain ⟨a,e⟩ := nv
  refine ⟨a,⟨p,e,y,b⟩,?_⟩
  rintro v ⟨q,m,k,w'⟩
  exact G.ownerUnique e ((G.pairUnique n y b k w').symm ▸ m)

theorem oneSide (z t : G.Row) : G.two G.v z t ↔ G.sigma t=z := by
  constructor
  · rintro ⟨d,f,j,m⟩
    exact (G.exactEdge _ _).mp (G.sym ((show d=G.W t from G.name G.second f m) ▸ j))
  · intro e;exact ⟨_,G.Wcell t,G.sym ((G.exactEdge _ _).mpr e),(G.position G.second t).1⟩

theorem alternatives (z t : G.Row) : G.output z t G.v ↔
    (G.sigma t=z ∧ G.sigma z=t) ∨ ∃ r, G.step r z t ∧ G.step r t z := by
  constructor
  · rintro ⟨p,⟨_,_,e⟩,h,k⟩
    rcases e with rfl|⟨r,rfl⟩
    · exact Or.inl ⟨(G.oneSide _ _).mp h,(G.oneSide _ _).mp k⟩
    · exact Or.inr ⟨r,h,k⟩
  · rintro (⟨s,t'⟩|⟨r,h,k⟩)
    · exact ⟨_,⟨G.second,G.uv,Or.inl rfl⟩,(G.oneSide _ _).mpr s,(G.oneSide _ _).mpr t'⟩
    · exact ⟨G.W r,⟨G.second,G.uv,Or.inr ⟨r,rfl⟩⟩,h,k⟩
end Flag


theorem subsetBound {α : Type} (l k : List α) (n : l.Nodup) (m : k.Nodup)
    (h : ∀ a ∈ l, a ∈ k) : l.length ≤ k.length := by
  classical
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    have x := List.nodup_cons.mp n
    have y := h a (by simp)
    have v := List.length_pos_of_mem y
    have p := ih (k.erase a) x.2 (m.erase a) (by
      intro b z;exact m.mem_erase_iff.mpr
        ⟨fun e => x.1 (e ▸ z),h b (List.mem_cons_of_mem _ z)⟩)
    rw [List.length_erase_of_mem y] at p
    rw [List.length_cons];omega

namespace Flag.Seen
variable {G : Flag V} (H : Seen G)
def dense (r : G.Row) :=
  ∃ L : List G.Row, L.Nodup ∧ 52 ≤ L.length ∧ ∀ a ∈ L, ∃ b, H.record r a b

theorem closed (D : Rows G) {r : G.Row} (h : H.dense r) (z t : G.Row) :
    ¬ G.long r z t := by
  intro s
  obtain ⟨b,f,ne⟩ := G.follow s
  obtain ⟨L,n,l,d⟩ := h
  have n0 : r ∉ L := by
    intro m;obtain ⟨_,a⟩ := d _ m;exact (G.ends (H.sound a).1).2.1.1 rfl
  have n1 : G.sigma r ∉ L := by
    intro m;obtain ⟨_,a⟩ := d _ m;exact (G.ends (H.sound a).1).2.1.2 rfl
  have h0 := G.ends s.1
  have h1 := G.ends f.1
  have a : z ∉ L := fun m => (H.remaining s).2.1.2 (d _ m)
  have c : t ∉ L := fun m => (H.remaining s).2.2.2 (d _ m)
  have k : b ∉ L := fun m => (H.remaining f).2.2.2 (d _ m)
  have nd : (G.sigma r :: r :: b :: z :: t :: L).Nodup := by
    simp only [List.nodup_cons,List.mem_cons,not_or]
    exact ⟨⟨G.noFix r,h1.2.2.2,h0.2.1.2,h0.2.2.2,n1⟩,
      ⟨Ne.symm h1.2.2.1,Ne.symm h0.2.1.1,Ne.symm h0.2.2.1,n0⟩,
      ⟨ne,Ne.symm h1.1,k⟩,⟨h0.1,a⟩,c,n⟩
  have q := subsetBound _ D.all nd D.nd (fun z _ => D.full z)
  simp only [List.length_cons,D.size] at q
  omega

theorem exceptOne (D : Rows G) (r : G.Row) (m : ∀ s, s≠r → H.dense s) :
    G.sigma (G.sigma r)=r := by
  apply Classical.byContradiction;intro e
  obtain ⟨s,v⟩ := (G.exactTest r).mp e
  exact H.closed D (m s (Ne.symm (G.ends v.1).2.1.1)) _ _ v

theorem oneCopy (D : Rows G) (r : G.Row) (m : ∀ s, s≠r → H.dense s) :
    G.CopySet (G.support r) :=
  ⟨_,_,_,_,_,_,_,_,_,_,G.embedding rfl (H.exceptOne D r m),rfl⟩

theorem denseCopies (D : Rows G) (C : RingOrder G) (m : ∀ s, H.dense s) :
    ∃ sets : List (V → Prop), sets.Nodup ∧ sets.length=28 ∧ ∀ S ∈ sets, G.CopySet S :=
  G.twentyEight D C (fun r => H.exceptOne D r (fun s _ => m s))
end Flag.Seen

-- Numerical consequences of the incidence counts stated in the paper.
theorem capacity (c h m : Nat) (partition : 3024 + 2*c = 2*h + 56 + 2*m) :
    h+m=1484+c := by omega

theorem aggregate (P M : Nat) (events : List Nat)
    (mass : events.sum=10*P)
    (lower : 28*M ≤ events.sum) : (28*M+9)/10 ≤ P := by omega


namespace Flag.Seen
variable {G : Flag V} (H : Seen G)

-- On a tight residual graph the two neighbours are the successor and predecessor.
def tight := (∀ z, G.sigma (G.sigma z)≠z) ∧
    ∀ z t, H.residual z t → G.sigma z=t ∨ G.sigma t=z

theorem forward (k : H.tight) {r z t : G.Row} (w : G.long r z t) :
    G.sigma z=t :=
  (k.2 z t (H.remaining w).1).resolve_right ((G.cover z t).mp ⟨r,w.1⟩).2

theorem carry (k : H.tight) {r z : G.Row} (w : G.long r z (G.sigma z))
    (t : G.Row) (p : H.residual z t) : G.long r t (G.sigma t) := by
  rcases k.2 z t p with e|e
  · subst t;obtain ⟨b,v,_⟩ := G.follow w
    exact (H.forward k v).symm ▸ v
  · obtain ⟨b,v,_⟩ := G.precede w
    have g : b=t := by
      have m := congrArg G.back ((H.forward k v).trans e.symm)
      rwa [G.backSigma,G.backSigma] at m
    subst b;rw [e];exact v

def linked (a b : G.Row) := ∀ S : G.Row → Prop, S a →
  (∀ z t, S z → H.residual z t → S t) → S b

theorem outsideSource (k : H.tight) {r z : G.Row} (w : G.long r z (G.sigma z)) :
    ¬H.linked z r := by
  intro e
  have h := e (fun t => G.long r t (G.sigma t)) w (fun _ _ a => H.carry k a _)
  exact (G.ends h.1).2.1.1 rfl

theorem recoverDirection (k : H.tight) (r z : G.Row) :
    H.linked z r ∧ H.free r z ↔ G.sigma r=z := by
  constructor
  · rintro ⟨c,h⟩
    apply Classical.byContradiction;intro e
    obtain ⟨t,s⟩ := G.next (r:=r) (z:=z) ⟨h.1,e⟩
    have p : H.residual z t := by
      refine ⟨(G.ends s).1,?_⟩
      rintro ⟨a,y⟩
      have eq := G.labelUnique s (H.sound y).1
      subst a;exact h.2 ⟨_,y⟩
    have q := (k.2 z t p).resolve_right ((G.cover _ _).mp ⟨r,s⟩).2
    subst t
    exact H.outsideSource k ⟨s,fun v => ((G.cover _ _).mp ⟨r,v⟩).2 rfl⟩ c
  · intro e;subst z
    refine ⟨?_,G.noFix r,?_⟩
    · intro S m j
      exact j _ _ m ⟨G.noFix r,by
        rintro ⟨a,y⟩;exact (H.visible r).2 ⟨a,H.swap y⟩⟩
    · rintro ⟨_,y⟩;exact (G.ends (H.sound y).1).2.1.2 rfl

end Flag.Seen


namespace Examples
def A : List Nat := [44, 45, 21, 1, 25, 18, 34, 22, 10, 13, 17, 20, 15, 47, 35, 28, 40, 33, 38, 16, 42, 27, 30, 54, 37, 8, 39, 11]
def B : List Nat := [23, 52, 31, 2, 29, 12, 49, 0, 19, 55, 36, 6, 4, 5, 41, 7, 14, 26, 53, 46, 24, 43, 51, 9, 50, 3, 48, 32]
def starter : List (Nat × Nat) :=
  [(21, 48), (45, 15), (18, 43), (38, 6), (29, 52), (11, 33), (39, 4), (49, 13), (44, 7), (16, 34), (30, 47), (8, 24), (17, 32), (36, 50), (46, 3), (10, 22), (20, 31), (55, 9), (26, 35), (53, 5), (51, 2), (19, 25), (37, 42), (23, 27), (54, 1), (12, 14), (40, 41)]

def order : List Nat := [0, 28, 18, 46, 42, 14, 12, 40, 41, 13, 49, 21, 48, 20, 31, 3, 4, 32, 17, 45, 15, 43, 27, 55, 9, 37, 6, 34, 8, 36, 51, 23, 2, 30, 47, 19, 25, 53, 35, 7, 26, 54, 1, 29, 52, 24, 16, 44, 38, 10, 22, 50, 39, 11, 33, 5]

def label (x y : Nat) := ((if x==55 then y else x)+(if y==55 then x else y))%55
def interior (l : List Nat) := (l.zip l.tail).map fun p => label p.1 p.2
def fills (n : Nat) (a : List Nat) :=
  a.length == n && (List.range n).all fun j => a.contains j
def closedHalf (l : List Nat) :=
  l.length == 28 && label l.head! l.getLast! == 0 && l.all fun j => l.contains (55-j)
def rainbow := fills 56 (A++B) && closedHalf A && closedHalf B &&
  fills 55 (0 :: (interior A ++ interior B))
def cyclic := fills 56 (0::28::starter.flatMap fun p => [p.1,p.2]) &&
  fills 28 (0::starter.map fun p => (p.2+56-p.1)%56)

def ringPairs := ((order.tail ++ [0]).zip order).zipIdx
def ofColour (a b r : Nat) := starter.any fun p =>
  (((p.1+r)%56==a) && ((p.2+r)%56==b)) || (((p.1+r)%56==b) && ((p.2+r)%56==a))
def uses (r : Nat) := ringPairs.countP fun p =>
  p.2%2==1 && ofColour p.1.1 p.1.2 r
def verifyOrder := fills 56 order && (order.head! == 0) &&
  (ringPairs.all fun p => if p.2%2==0 then p.1.1==(p.1.2+28)%56
    else ofColour p.1.1 p.1.2 0 || ofColour p.1.1 p.1.2 19) &&
    uses 0 == 14 && uses 19 == 14

set_option maxRecDepth 10000 in
theorem checkOrder : verifyOrder=true := by decide +kernel
set_option maxRecDepth 10000 in
theorem twoPaths : rainbow=true := by decide +kernel
set_option maxRecDepth 10000 in
theorem differences : cyclic=true := by decide +kernel
end Examples

end S865

#print axioms S865.Flag.first
#print axioms S865.Flag.second
#print axioms S865.Flag.apart
#print axioms S865.Flag.diffRow
#print axioms S865.Flag.position
#print axioms S865.Flag.name
#print axioms S865.Flag.outside
#print axioms S865.Flag.rowUnique
#print axioms S865.Flag.nextRow
#print axioms S865.Flag.meetRow
#print axioms S865.Flag.Wcell
#print axioms S865.Flag.Ucell
#print axioms S865.Flag.Wu
#print axioms S865.Flag.Uv
#print axioms S865.Flag.inCol
#print axioms S865.Flag.inRow
#print axioms S865.Flag.sigmaEdge
#print axioms S865.Flag.backEdge
#print axioms S865.Flag.exactEdge
#print axioms S865.Flag.backSigma
#print axioms S865.Flag.sigmaBack
#print axioms S865.Flag.noFix
#print axioms S865.Flag.ends
#print axioms S865.Flag.next
#print axioms S865.Flag.previous
#print axioms S865.Flag.stepUnique
#print axioms S865.Flag.prevUnique
#print axioms S865.Flag.labelUnique
#print axioms S865.Flag.cover
#print axioms S865.Flag.follow
#print axioms S865.Flag.precede
#print axioms S865.Flag.exactTest
#print axioms S865.Flag.Seen.remaining
#print axioms S865.Flag.Seen.visible
#print axioms S865.Flag.Seen.absent
#print axioms S865.Flag.Seen.kept
#print axioms S865.Flag.Seen.localForce
#print axioms S865.Flag.escape
#print axioms S865.Flag.noLong
#print axioms S865.Flag.forced
#print axioms S865.Flag.RingOrder.bound
#print axioms S865.Flag.RingOrder.distinct
#print axioms S865.Flag.RingOrder.consecutive
#print axioms S865.Flag.RingOrder.pure
#print axioms S865.Flag.RingOrder.ringForces
#print axioms S865.Count.paired
#print axioms S865.Count.same
#print axioms S865.Count.mapND
#print axioms S865.Count.parity
#print axioms S865.Count.evenMono
#print axioms S865.Flag.listSteps
#print axioms S865.Flag.cutMate
#print axioms S865.Flag.RingOrder.different
#print axioms S865.Flag.RingOrder.chordPure
#print axioms S865.Flag.RingOrder.chordForces
#print axioms S865.Flag.lower
#print axioms S865.Flag.disjoint
#print axioms S865.Flag.level
#print axioms S865.Flag.deep
#print axioms S865.Flag.distinctTen
#print axioms S865.Flag.embedding
#print axioms S865.Flag.recover
#print axioms S865.Flag.countSplit
#print axioms S865.Flag.twentyEight
#print axioms S865.Flag.main
#print axioms S865.Flag.ownerUnique
#print axioms S865.Flag.pairUnique
#print axioms S865.Flag.assignment
#print axioms S865.Flag.oneSide
#print axioms S865.Flag.alternatives
#print axioms S865.subsetBound
#print axioms S865.Flag.Seen.closed
#print axioms S865.Flag.Seen.exceptOne
#print axioms S865.Flag.Seen.oneCopy
#print axioms S865.Flag.Seen.denseCopies
#print axioms S865.capacity
#print axioms S865.aggregate
#print axioms S865.Flag.Seen.forward
#print axioms S865.Flag.Seen.carry
#print axioms S865.Flag.Seen.outsideSource
#print axioms S865.Flag.Seen.recoverDirection
#print axioms S865.Examples.checkOrder
#print axioms S865.Examples.twoPaths
#print axioms S865.Examples.differences
