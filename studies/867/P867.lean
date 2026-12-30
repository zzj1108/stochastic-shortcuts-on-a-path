import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace S867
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

def H (x : X) := ∀ {a b c}, T.E a b c → (b=x ∨ c=x) → T.s b≠c → T.E a c b
theorem hb {k z : X} (p : T.E k z (T.s z)) (h : T.H z) : T.E k (T.j z) z := by
  obtain ⟨d,q⟩ := (T.ac _ _).mpr (T.abE p)
  have e : T.s d=z := by
    apply Classical.byContradiction;intro ne
    have m := T.uc (h q (.inr rfl) ne) p
    exact (T.bcE q).2 m.symm
  have eq : d=T.j z := T.inj (e.trans (T.sj z).symm)
  exact eq ▸ q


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
structure Roster (Y : Type) where
  L : List Y
  nd : L.Nodup
  size : L.length=56
  full : ∀ z, z ∈ L

def pairs (z x : X) := ∃ a, T.E a z x ∧ T.E a x z
theorem apart {z x : X} (m : T.pairs z x) :
    z≠x ∧ T.s z≠x ∧ T.j z≠x := by
  obtain ⟨a,p,q⟩ := m
  exact ⟨(T.bcE p).1,(T.bcE q).2,fun e =>
    (T.bcE p).2 ((congrArg T.s e.symm).trans (T.sj _))⟩

noncomputable def neighbours (R : Roster X) (z : X) : List X := by
  classical
  exact R.L.filter (fun x => decide (T.pairs z x))
noncomputable def deg (R : Roster X) (z : X) := (T.neighbours R z).length

theorem neigh (R : Roster X) (z x : X) :
    x ∈ T.neighbours R z ↔ T.pairs z x := by
  classical
  simp [neighbours,R.full]
theorem nodup (R : Roster X) (z : X) (n : T.s (T.s z)≠z) :
    (z::T.s z::T.j z::T.neighbours R z).Nodup := by
  classical
  have d : (T.neighbours R z).Nodup := R.nd.sublist List.filter_sublist
  simp only [List.nodup_cons,List.mem_cons,not_or,T.neigh]
  exact ⟨⟨Ne.symm (T.nf z), fun e => T.nf z ((congrArg T.s e).trans (T.sj z)),
      fun h => (T.apart h).1 rfl⟩,
    ⟨fun e => n ((congrArg T.s e).trans (T.sj z)), fun h => (T.apart h).2.1 rfl⟩,
    fun h => (T.apart h).2.2 rfl,d⟩

theorem saturated (R : Roster X) (z : X) (n : T.s (T.s z)≠z) (d : 53≤T.deg R z) : T.H z := by
  have all : ∀ x, z≠x → T.s z≠x → T.s x≠z → T.pairs z x := by
    intro x i j k
    apply Classical.byContradiction;intro bad
    have u : x ∉ z::T.s z::T.j z::T.neighbours R z := by
      simp only [List.mem_cons,not_or,T.neigh]
      exact ⟨Ne.symm i,Ne.symm j,fun e => k ((congrArg T.s e).trans (T.sj z)),bad⟩
    have y := subsetBound _ R.L (List.nodup_cons.mpr ⟨u,T.nodup R z n⟩)
      R.nd (fun b _ => R.full b)
    simp only [List.length_cons,R.size] at y;unfold deg at d;omega
  intro a b c h e w
  rcases e with rfl|rfl
  · obtain ⟨k,p,q⟩ := all c (T.bcE h).1 w (T.bcE h).2
    exact (T.ua p h) ▸ q
  · obtain ⟨k,p,q⟩ := all b (Ne.symm (T.bcE h).1) (T.bcE h).2 w
    exact (T.ua q h) ▸ p

-- One record is specified by a triple and its image under an involution.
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
theorem aligned {z k : X} (q : T.four z k) (r : T.E z k (T.j z)) :
    T.s (T.s k) = k := T.ub (T.right q).1.1 r
theorem shorter {z k : X} (q : T.six z k) : T.four z k :=
  ⟨q.1, q.2.choose, q.2.choose_spec.1⟩
theorem shift {z k : X} (q : T.six z k) : T.E (T.s (T.s k)) (T.j z) z := by
  obtain ⟨l,b,r,t⟩ := q
  rw [T.join l r];exact t.2.2
theorem clean {z k : X} (q : T.six z k) (g : T.H z) : T.s (T.s k)=k :=
  T.ua (T.shift q) (T.hb q.1.1.1 g)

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
theorem half {z k : X} (q : T.six z k) (r : T.six (T.j z) (T.sq k)) :
    T.E (T.pow4 k) (T.j (T.j z)) (T.j z) ∧ T.E (T.sq k) (T.j z) z :=
  ⟨T.shift r, T.shift q⟩
theorem fromSteps {a k : X} (h : T.cycle4 a) (e : T.E k a (T.s a))
    (q : ∀ b d, T.on4 a b → T.E d b (T.s b) → T.six b d) :
    T.closed4 a k := by
  have eq : T.j a = T.s (T.sq a) := by
    have v := congrArg T.j h.1
    unfold pow4 sq at v;rw [T.js] at v;exact v.symm
  have e2 : T.j (T.j a) = T.sq a := by rw [eq,T.js]
  have e3 : T.j (T.j (T.j a)) = T.s a := by rw [e2,sq,T.js]
  have f := q a k (.inl rfl) e
  have g := q (T.j a) (T.sq k) (.inr (.inr (.inr eq))) (by rw [T.sj];exact T.shift f)
  have j := q (T.j (T.j a)) (T.pow4 k) (.inr (.inr (.inl e2))) (by rw [T.sj];exact T.shift g)
  exact ⟨h,f,g,j,q _ _ (.inr (.inl e3)) (by rw [T.sj];exact T.shift j)⟩
theorem orbit {z k : X} (q : T.closed4 z k) : T.pow8 k=k := by
  obtain ⟨h,e,_,_,t⟩ := q
  have p := T.shift t
  have m := congrArg (fun a => T.j (T.j (T.j a))) h.1
  simp only [pow4,sq,T.js] at m
  rw [← m,T.js] at p
  exact T.ua p e.1.1.1
theorem splitOrbit {z k : X} (q : T.closed4 z k) :
    T.sq k=k ∨ T.cycle4 k ∨ T.cycle8 k := by
  by_cases h : T.pow4 k=k
  · by_cases n : T.sq k=k
    · exact .inl n
    · exact .inr (.inl ⟨h,n⟩)
  · exact .inr (.inr ⟨T.orbit q,h⟩)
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

-- Two exclusive first coordinates and two exclusive second coordinates.
theorem blocked {a k d : X} (q : T.closed4 a k) (p : T.pow4 k=k)
    (b : T.on4 k d) : ¬ T.E d (T.j d) a := by
  have A := T.shift q.2.1
  have B := q.2.2.1.1.1.2
  rw [T.sj,T.prev2 q.1.1,T.prev3 p] at B
  have m := q.2.2.2.2
  rw [T.prevNext q.1.1,p] at m
  have C := T.right (T.shorter m)
  have D : T.E (T.s a) (T.pow4 k) (T.j (T.s a)) := C.1.1
  have F := C.2.1
  change T.E (T.j (T.pow4 k)) (T.s (T.s a)) (T.j (T.s a)) at F
  rw [T.js,p] at D F
  intro r
  rcases b with h|h|h|h
  · subst d;exact T.avoid q (.inr (.inr (.inl (T.ua r B))))
  · subst d;rw [T.js] at r
    exact T.avoid q (.inl (T.inj (T.ua r D)))
  · subst d
    have y := congrArg T.j (T.ub r A)
    rw [T.prev2 q.1.1] at y
    simp only [sq,T.js] at y
    exact T.avoid q (.inr (.inr (.inl y)))
  · subst d
    rw [T.prev3 p] at r
    have y := T.ub r F
    rw [T.prev2 p] at y
    exact T.avoid q (.inl (T.inj (T.inj y)))
theorem moveTwo {k d : X} (p : T.pow4 k=k) (b : T.on4 k d) :
    T.on4 (T.sq k) d := by
  unfold on4
  change d=T.sq k ∨ d=T.s (T.sq k) ∨ d=T.pow4 k ∨ d=T.s (T.pow4 k)
  rw [p]
  rcases b with e|e|e|e
  · exact .inr (.inr (.inl e))
  · exact .inr (.inr (.inr e))
  · exact .inl e
  · exact .inr (.inl e)
theorem noReturn {a k d c : X} (q : T.closed4 a k) (p : T.pow4 k=k)
    (b : T.on4 k d) (u : T.on4 a c) : ¬ T.E d (T.j d) c := by
  have x := T.rotate q
  have y := T.rotate x
  change T.closed4 _ (T.pow4 k) at y
  rw [p] at y
  have m : T.pow4 (T.sq k)=T.sq k := congrArg T.sq p
  rcases u with e|e|e|e
  · subst c;exact T.blocked q p b
  · subst c;rw [← T.prevNext q.1.1];exact T.blocked (T.rotate y) m (T.moveTwo p b)
  · subst c;rw [← T.prev2 q.1.1];exact T.blocked y p b
  · subst c;rw [T.prev3 q.1.1];exact T.blocked x m (T.moveTwo p b)
theorem noBackLink {a k d c : X} (q : T.closed4 a k) (p : T.pow4 k=k)
    (b : T.on4 k d) (u : T.on4 a c) : ¬ T.six d c := by
  rintro ⟨l,v,r,t⟩
  have e : T.on4 a (T.sq c) := by
    rcases u with f|f|f|f
    · subst c;exact .inr (.inr (.inl rfl))
    · subst c;exact .inr (.inr (.inr rfl))
    · subst c;exact .inl q.1.1
    · subst c;exact .inr (.inl (congrArg T.s q.1.1))
  rw [← T.join l r] at t
  exact T.noReturn q p b e t.1.2

-- The very first L partner of a returning marker is forbidden.
theorem blockEntry {a k d : X} (q : T.closed4 a k) (p : T.pow4 k=k)
    (b : T.on4 k d) : ¬ T.E (T.j d) a (T.s d) := by
  have A := q.2.1.1.1.1
  have B := q.2.2.1.1.2.2
  rw [T.sj,T.prev2 q.1.1,T.prev3 p] at B
  have m := q.2.2.2.2
  rw [T.prevNext q.1.1,p] at m
  obtain ⟨l,v,r,t⟩ := m
  have y : T.pow4 k=v := T.join l r
  rw [p] at y;subst v
  have C := t.1.2
  have D := (T.right (T.shorter q.2.2.1)).2.1
  rw [T.js] at C
  change T.E (T.j (T.pow4 k)) (T.s (T.j a)) (T.j (T.j a)) at D
  rw [p,T.sj,T.prev2 q.1.1] at D
  intro e
  rcases b with h|h|h|h
  · subst d
    exact T.avoid q (.inr (.inl (T.inj (T.uc e D))))
  · subst d;rw [T.js] at e
    have w := congrArg T.j (T.uc e A)
    rw [T.js,T.js] at w
    have g := congrArg T.j w
    rw [T.js] at g
    exact T.avoid q (.inr (.inr (.inr (g.trans (T.prev3 q.1.1).symm))))
  · subst d
    have val : T.j (T.sq k) = T.s k := T.js _
    rw [val,T.prev3 p] at e
    exact T.avoid q (.inr (.inl (T.inj (T.ua e B))))
  · subst d
    change T.E (T.j (T.s (T.sq k))) a (T.pow4 k) at e
    rw [T.js,p] at e
    have f := congrArg T.j (T.ua e C)
    simp only [sq,T.js] at f
    have w := congrArg T.j f
    rw [T.js] at w
    exact T.avoid q (.inr (.inr (.inr (w.trans (T.prev3 q.1.1).symm))))
theorem noFirst {a k d c : X} (q : T.closed4 a k) (p : T.pow4 k=k)
    (b : T.on4 k d) (u : T.on4 a c) : ¬ T.Lpair c d (T.s d) := by
  intro e
  have x := T.rotate q
  have y := T.rotate x
  change T.closed4 _ (T.pow4 k) at y
  rw [p] at y
  have m : T.pow4 (T.sq k)=T.sq k := congrArg T.sq p
  have r := e.2
  rcases u with h|h|h|h
  · subst c;rw [← T.prevNext q.1.1] at r
    exact T.blockEntry (T.rotate y) m (T.moveTwo p b) r
  · subst c;change T.E _ (T.sq a) _ at r;rw [← T.prev2 q.1.1] at r
    exact T.blockEntry y p b r
  · subst c;rw [T.prev3 q.1.1] at r
    exact T.blockEntry x m (T.moveTwo p b) r
  · subst c;change T.E _ (T.pow4 a) _ at r;rw [q.1.1] at r
    exact T.blockEntry q p b r

-- Each successful start pays for two H records. Their unordered
-- anchors determine their source and then the start and stage.
def ticket (z k : X) (i : Bool) (a b : X) :=
  if i then (a=T.j z ∧ b=T.sq k) ∨ (b=T.j z ∧ a=T.sq k)
  else (a=T.s z ∧ b=T.s k) ∨ (b=T.s z ∧ a=T.s k)
def source (z : X) (i : Bool) := if i then z else T.j z
theorem paid {z k : X} (q : T.six z k) {i : Bool} {a b : X}
    (h : T.ticket z k i a b) :
    T.Hpair (T.source z i) a b := by
  cases i
  · have e := q.1.2
    change (a=T.s z ∧ b=T.s k) ∨ (b=T.s z ∧ a=T.s k) at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨e.2,e.1⟩
    · exact e
  · obtain ⟨l,v,r,t⟩ := q
    have p : T.sq k=v := T.join l r
    subst v
    change (a=T.j z ∧ b=T.sq k) ∨ (b=T.j z ∧ a=T.sq k) at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨t.1.2,t.1.1⟩
    · exact t.1
theorem crossStage {z k y m a b : X} (p : T.cycle4 z)
    (q : T.six z k) (r : T.six y m) (h : T.ticket z k false a b)
    (g : T.ticket y m true a b) : False := by
  have e : T.j z=y := T.ua (T.paid q h).1 (T.paid r g).1
  subst y
  have d : T.s z ≠ T.j (T.j z) := by
    rw [T.prev2 p.1];exact fun t => T.nf z (T.inj t.symm)
  have v : T.s k ≠ T.j (T.j z) := by
    rw [T.prev2 p.1];exact fun t => (T.acE q.1.1.1).1 (T.inj t)
  change (a=T.s z ∧ b=T.s k) ∨ (b=T.s z ∧ a=T.s k) at h
  change (a=T.j (T.j z) ∧ b=T.sq m) ∨ (b=T.j (T.j z) ∧ a=T.sq m) at g
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact g.elim (fun w => d w.1) (fun w => v w.1)
  · exact g.elim (fun w => v w.1) (fun w => d w.1)
theorem uniqueCharge {z k y m a b : X} {i j : Bool} (p : T.cycle4 z) (u : T.cycle4 y)
    (q : T.six z k) (r : T.six y m) (h : T.ticket z k i a b)
    (g : T.ticket y m j a b) : z=y ∧ i=j := by
  have w := T.ua (T.paid q h).1 (T.paid r g).1
  cases i <;> cases j
  · exact ⟨T.ji w,rfl⟩
  · exact False.elim (T.crossStage p q r h g)
  · exact False.elim (T.crossStage u r q g h)
  · exact ⟨w,rfl⟩
theorem familyBounds (starts packets copies : Nat)
    (inc : 2*starts+copies ≤ 1540) (fourEach : 4*packets ≤ starts) :
    starts ≤ 770 ∧ packets ≤ 192 ∧ 8*packets+copies ≤ 1540 := by omega
theorem evenBounds (packets oddTargets : Nat) (total : 16*packets ≤ 56*54 + 8*oddTargets) :
    2*packets ≤ 378 + oddTargets := by omega

end Table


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

-- Expand a pair in the neighbouring claw into shared edges.
-- F is its second child, M,N the points on the first child branch.
def fork (D F M N r t : V) :=
  G.external D ∧ ∃ d, G.A D d ∧ G.A F d ∧
    (∃ b, G.A r b ∧ G.A M b ∧ G.A b d) ∧
    (∃ c, G.A t c ∧ G.A N c ∧ G.A c d)
def atV (z k : G.Row) (D : V) :=
  G.fork D (G.W k) z.val (G.U (G.sigma z)) G.u G.i
def atU (z k : G.Row) (D : V) :=
  G.fork D (G.U k) z.val (G.W (G.back z)) G.v G.i

theorem dualH (z k : G.Row) (D : V) :
    G.atV z k D ↔ G.stamp k z (G.sigma z) D := by
  constructor
  · rintro ⟨p,d,j,h,⟨b,u,r,g⟩,⟨c,i,n,l⟩⟩
    have f := G.position G.first z
    have y : b=G.U z := G.uniq (G.diffRow G.first z) u r f.1 f.2.1
    subst b
    have b' := G.Ucell (G.sigma z)
    have w : c=(G.sigma z).val := G.uniq (Ne.symm b'.2) i n (G.sigma z).property.1 (G.sym b'.1)
    subst c
    exact ⟨p,d,⟨l,fun e => (G.outside (G.Ucell z)).2.1 (G.sym (e ▸ g))⟩,g,h,j⟩
  · rintro ⟨p,d,f,g,h,j⟩
    exact ⟨p,d,j,h,⟨_,(G.position G.first z).1,(G.Ucell z).1,g⟩,
      _,(G.sigma z).property.1,G.sym (G.Ucell _).1,f.1⟩
theorem dualV (z k : G.Row) (D : V) :
    G.atU z k D ↔ G.stamp z k (G.back z) D := by
  constructor
  · rintro ⟨p,d,j,g,⟨b,v,r,h⟩,⟨c,i,n,l⟩⟩
    have f := G.position G.second z
    have y : b=G.W z := G.uniq (G.diffRow G.second z) v r f.1 f.2.1
    subst b
    have b' := G.Wcell (G.back z)
    have w : c=(G.back z).val := G.uniq (Ne.symm b'.2) i n (G.back z).property.1 (G.sym b'.1)
    subst c
    exact ⟨p,d,⟨l,fun e => (G.outside (G.Wcell z)).2.1 (G.sym (e ▸ h))⟩,g,h,j⟩
  · rintro ⟨p,d,f,g,h,j⟩
    exact ⟨p,d,j,g,⟨_,(G.position G.second z).1,(G.Wcell z).1,h⟩,
      _,(G.back z).property.1,G.sym (G.Wcell _).1,f.1⟩
theorem adjacentExists (z : G.Row) :
    (∃ k D, G.atV z k D) ↔ G.sigma (G.sigma z) ≠ z := by
  constructor
  · rintro ⟨k,D,e⟩
    exact ((G.cover _ _).mp ⟨k,G.forget ((G.dualH _ _ _).mp e)⟩).2
  · intro f
    obtain ⟨k,h⟩ := G.triple.seed (z:=z) f
    obtain ⟨D,e⟩ := G.parent h
    exact ⟨k,D,(G.dualH _ _ _).mpr e⟩
theorem reverseArc {z k : G.Row} {D : V} (e : G.atV z k D) :
    G.A (G.atRow D (G.sigma z)) (G.U z) := by
  obtain ⟨p,d,f,g,_,j⟩ := (G.dualH _ _ _).mp e
  rw [← G.name p.1 f j]
  exact G.sym g
theorem reverseCharacterization {z k : G.Row} {D F : V} (e : G.atV z k D)
    (m : G.external F) : G.A (G.atRow F (G.sigma z)) (G.U z) ↔ F=D := by
  constructor
  · intro h
    have p := (G.dualH _ _ _).mp e
    obtain ⟨u,d,f,g,b,j⟩ := p
    have a := G.position m.1 (G.sigma z)
    have y := G.inRow (G.Ucell z) a.2 f (G.sym h) g
    exact G.uniq (Ne.symm (G.outside f).1) m.1.1 (G.sym (y ▸ a.1)) u.1.1 (G.sym j)
  · intro h;subst F;exact G.reverseArc e

theorem shared {z y k : G.Row} {D : V} (p : G.atV z k D) (q : G.atV y k D) :
    z=y := by
  obtain ⟨u,d,f,_,h,j⟩ := (G.dualH _ _ _).mp p
  obtain ⟨_,e,g,_,b,l⟩ := (G.dualH _ _ _).mp q
  have m := G.uniq (G.deep u.1 (G.Wcell k)) j h l b
  subst e
  exact G.triple.inj (G.rowUnique f g)

theorem forceEight {z k : G.Row} {D : V} (q : G.triple.closed4 z k)
    (a : G.atV z k D) (b : ∃ t, G.atV (G.back (G.back z)) t D) :
    G.triple.cycle8 k := by
  refine ⟨G.triple.orbit q,?_⟩
  intro r
  obtain ⟨t,v⟩ := b
  have e := G.triple.half q.2.1 q.2.2.1
  have h : G.triple.pow4 k=t := G.labelUnique e.1 (by
    have u := G.forget ((G.dualH _ _ _).mp v)
    rw [G.sigmaBack] at u
    exact u)
  have w := G.shared a (show G.atV (G.back (G.back z)) k D from (h.symm.trans r) ▸ v)
  exact q.1.2 ((G.triple.prev2 q.1.1).symm.trans w.symm)

theorem realized {k : G.Row} (q : G.sigma (G.sigma k)=k) :
    G.CopySet (G.support k) :=
  ⟨_,_,_,_,_,_,_,_,_,_,G.embedding (r:=k) rfl q,rfl⟩
theorem sparse {z k b : G.Row} {D F : V}
    (h : G.atV z k D) (v : G.atU z b F)
    (l : G.triple.Lpair k z (G.sigma z))
    (m : G.triple.Hpair (G.back z) (G.sigma k) (G.sigma z))
    (r : G.triple.Lpair z b (G.back z))
    (w : G.triple.Vpair (G.back b) (G.sigma z) (G.back z)) :
    G.sigma (G.sigma k)=b ∧ (k=b → G.CopySet (G.support k)) := by
  have e := G.forget ((G.dualH _ _ _).mp h)
  have f := G.forget ((G.dualV _ _ _).mp v)
  have y : G.sigma (G.sigma k)=b :=
    G.triple.join (z:=z) (k:=k) (b:=b) ⟨⟨e,l.2⟩,m⟩ ⟨⟨f,r.2⟩,w⟩
  exact ⟨y,fun p => G.realized (y.trans p.symm)⟩
theorem onePosition (R : Table.Roster G.Row) {z k : G.Row}
    (q : G.triple.six z k) (d : 53 ≤ G.triple.deg R z) :
    G.CopySet (G.support k) := by
  have n := (G.triple.bcE q.1.1.1).2
  exact G.realized (G.triple.clean q (G.triple.saturated R z n d))
theorem twoOrbits {a : G.Row} (start : G.triple.cycle4 a)
    (allSteps : ∀ z k, G.triple.cycle4 z → G.step k z (G.sigma z) → G.triple.closed4 z k)
    (noEight : ∀ z, ¬ G.triple.cycle8 z)
    (atMost : ∀ k c, G.triple.cycle4 k → ¬G.triple.on4 a k →
      G.triple.cycle4 c → ¬G.triple.on4 k c → G.triple.on4 a c) :
    ∃ r : G.Row, G.CopySet (G.support r) := by
  obtain ⟨k,e⟩ := G.triple.seed start.2
  have q := allSteps a k start e
  rcases G.triple.splitOrbit q with v|v|v
  · exact ⟨k,G.realized v⟩
  · obtain ⟨c,p⟩ := G.triple.seed v.2
    have t := allSteps k c v p
    rcases G.triple.splitOrbit t with f|f|f
    · exact ⟨c,G.realized f⟩
    · have b := atMost k c v (G.triple.avoid q) f (G.triple.avoid t)
      exact False.elim (G.triple.noFirst q v.1 (.inl rfl) b t.2.1.1.1)
    · exact False.elim (noEight c f)
  · exact False.elim (noEight k v)

-- Literal pair with anchors r,t in the chart rooted at x. Its
-- two non-root branches have parents F (second) and Z (first).
def meets3 (a b c : V) := ∃ w, G.A a w ∧ G.A b w ∧ G.A c w
def nearPair (F Z D r t : V) :=
  G.external D ∧ G.meets3 (G.mu D F) (G.mu t Z) r ∧
    G.meets3 (G.mu D F) (G.mu r Z) t
theorem uniqueMeet {a b u : V} (n : a≠b) (p : G.A a u) (q : G.A b u) :
    G.mu a b=u := by
  have l := G.meet n (G.tri (G.sym p) (G.sym q))
  exact G.uniq n l.1 l.2 p q
theorem branchMeet {D w : V} {k : G.Row} (e : G.external D) (c : G.cell w k)
    {a : V} (m : G.A G.x a) (n : a≠D) (b : G.A a w) :
    G.A D (G.mu D w) ∧ G.A w (G.mu D w) := by
  apply G.meet (G.deep e.1 c)
  intro h
  exact (G.outside c).1 (G.uniq n b h (G.sym m) (G.sym e.1.1))
theorem expandPair {F Z M N r t D : V}
    (l : G.mu t Z=M) (g : G.mu r Z=N)
    (f : G.external D → G.A D (G.mu D F) ∧ G.A F (G.mu D F)) (n : G.external D → D≠F) :
    G.nearPair F Z D r t ↔ G.fork D F M N r t := by
  unfold nearPair
  rw [l,g]
  constructor
  · rintro ⟨p,⟨b,i,j,k⟩,⟨c,a,h,u⟩⟩
    exact ⟨p,_,(f p).1,(f p).2,⟨b,k,j,G.sym i⟩,c,u,h,G.sym a⟩
  · rintro ⟨p,d,a,b,⟨y,m,k,h⟩,⟨w,i,j,v⟩⟩
    rw [G.uniqueMeet (n p) a b]
    exact ⟨p,⟨y,G.sym h,k,m⟩,w,G.sym v,j,i⟩
theorem atVPair (z k : G.Row) (D : V) :
    G.nearPair (G.W k) (G.W z) D G.u G.i ↔ G.atV z k D :=
  G.expandPair
    (G.uniqueMeet (Ne.symm (G.Wcell z).2) z.property.1 (G.sym (G.Wcell z).1))
    (G.uniqueMeet (fun y => (G.outside (G.Wcell z)).2.2 (y ▸ G.xu))
      (G.position G.first (G.sigma z)).1 (G.sym (G.sigmaEdge z)))
    (fun e => G.branchMeet e (G.Wcell k) G.xv e.2.2 (G.position G.second k).1)
    (fun e => G.deep e.1 (G.Wcell k))
theorem atUPair (z k : G.Row) (D : V) :
    G.nearPair (G.U k) (G.U z) D G.v G.i ↔ G.atU z k D :=
  G.expandPair
    (G.uniqueMeet (Ne.symm (G.Ucell z).2) z.property.1 (G.sym (G.Ucell z).1))
    (G.uniqueMeet (fun y => (G.outside (G.Ucell z)).2.2 (y ▸ G.xv))
      (G.position G.second (G.back z)).1 (G.sym (G.backEdge z)))
    (fun e => G.branchMeet e (G.Ucell k) G.xu e.2.1 (G.position G.first k).1)
    (fun e => G.deep e.1 (G.Ucell k))

-- The two neighbouring pairs supply the initial rows. The other
-- hypotheses only ask for their L partners and the H and V images.
theorem crossClaw {z k : G.Row} {D F : V}
    (h : G.nearPair (G.W k) (G.W z) D G.u G.i)
    (v : G.nearPair (G.U k) (G.U z) F G.v G.i)
    (l : G.step (G.back z) (G.sigma k) (G.sigma z))
    (m : G.step (G.back z) (G.sigma z) (G.sigma k))
    (r : G.step (G.back k) (G.sigma z) (G.back z))
    (w : G.step (G.back z) (G.sigma z) (G.back k)) :
    G.CopySet (G.support k) := by
  have a := (G.atVPair _ _ _).mp h
  have b := (G.atUPair _ _ _).mp v
  have e := G.forget ((G.dualH _ _ _).mp a)
  have f := G.forget ((G.dualV _ _ _).mp b)
  exact (G.sparse a b ⟨e,l⟩ ⟨l,m⟩ ⟨f,r⟩ ⟨r,w⟩).2 rfl

end Flag

namespace Witness
-- Six-bit entries, low to high, with 63 denoting a hole.
def ab : Nat := 0xfe387faaba29cb3c319a7925bafb2dda0d6208300118710528b20938f30d49341159751569b61979f71dfff822ae8a6acf0c729e4966becb6e863d350c00421c41462c824a3cc34e4d04525d45566d865a7dc75e8bffe0a29aabc31cb39259a7b2dbafdf48e100108310518720928b30d38f41149351559761969b71d79f8e1fffa6aae8c72cf09669e4b6ebec8378b60420c01461c424a2c834e3cc4524d05565d465a6d875e7dcaaba29fdf77f9a7925bafb2ddb7d3538f30dc9cc5e08300118710528b2098a382149341159751569b619ae8a6afff71e9e4966becb6edf4d763cc34e75fc310c00421c41462c824a8e08624d04525d45566d865aa29aab7bffdc9259a7b2dbafd35db730d38fcf07dd00108310518720928b8218a341149351559761969ba6aae87ddfff9669e4b6ebecd76df434e3cc7337b20420c01461c424a2c88628e04524d05565d465a6d8cb3c319a7925fdb67fdb7d35aaba2928b20938f30db98b5a08300118710579f71d8a3821493411597515cf0c729e4966fff61adf4d76ae8a6a2c824a3cc34e65bb2d0c00421c41467dc75e8e08624d04525d4556c31cb39259a76bffd8d35db7a29aab20928b30d38fbec6d900108310518771d79f8218a3411493515597c72cf09669e46d9fffd76df4a6aae824a2c834e3cc62f6ae0420c01461c475e7dc8628e04524d05565d49a7925bafb2ddb7d35fd757fcb3c3118710528b20938f30da94a5608300169b61979f71d8a38214934119e4966becb6edf4d76fff516cf0c721c41462c824a3cc34e557a290c00426d865a7dc75e8e08624d04529259a7b2dbafd35db75bffd4c31cb310518720928b30d38fae85d500108361969b71d79f8218a34114939669e4b6ebecd76df45d5fffc72cf01461c424a2c834e3cc52b5aa0420c065a6d875e7dc8628e04524d0bafb2ddb7d35aaba29cb3c31fd347f08300118710528b20938f30d99095259751569b61979f71d8a3821becb6edf4d76ae8a6acf0c72fff4120c00421c41462c824a3cc34e4539255d45566d865a7dc75e8e0862b2dbafd35db7a29aabc31cb34bffd000108310518720928b30d38f9e44d151559761969b71d79f8218a3b6ebecd76df4a6aae8c72cf04d1fff0420c01461c424a2c834e3cc4274a65565d465a6d875e7dc8628e0d378a138f30d28b209187105083001ff5dbf59751579f71d49341169b619cb3c31bafb2daaba299a7925860db53cc34e2c824a1c41460c0042fffdf45d45567dc75e4d04526d865acf0c72becb6eae8a6a9e49668348f630d38f20928b105187001083d7fff751559771d79f41149361969bc31cb3b2dbafa29aab9259a7d62de334e3cc24a2c81461c40420c0d36fff5565d475e7dc4524d065a6d8c72cf0b6ebeca6aae89669e4083001c3379d38f30d28b209187105597515ff1cbf49341169b6198a3821bafb2daaba299a7925db7d350c004275ccb13cc34e2c824a1c41465d4556fffcf04d04526d865a8e0862becb6eae8a6a9e4966df4d760010837307f230d38f20928b105187515597c7fff341149361969b8218a3b2dbafa29aab9259a7d35db70420c0c5ecdf34e3cc24a2c81461c45565d4c32fff4524d065a6d88628e0b6ebeca6aae89669e4d76df4187105083001b2f69938f30d28b20979f71d493411fedbbf8a3821597515aaba299a7925db7d35cb3c311c41460c0042658bad3cc34e2c824a7dc75e4d0452fffbec8e08625d4556ae8a6a9e4966df4d76cf0c7210518700108362c6ee30d38f20928b71d79f411493b7ffef8218a3515597a29aab9259a7d35db7c31cb31461c40420c0b5abdb34e3cc24a2c875e7dc4524d0b2efff8628e05565d4a6aae89669e4d76df4c72cf028b209187105083001a2b59538f30d49341169b6198a3821fe9abf79f71d9a7925db7d35cb3c31bafb2d2c824a1c41460c0042554aa93cc34e4d04526d865a8e0862fffae87dc75e9e4966df4d76cf0c72becb6e20928b1051870010835285ea30d38f41149361969b8218a3a7ffeb71d79f9259a7d35db7c31cb3b2dbaf24a2c81461c40420c0a56ad734e3cc4524d065a6d88628e0a2afff75e7dc9669e4d76df4c72cf0b6ebec38f30d28b20918710508300192749169b6198a382159751579f71dfe59bfdb7d35cb3c31bafb2daaba293cc34e2c824a1c41460c00424509a56d865a8e08625d45567dc75efff9e4df4d76cf0c72becb6eae8a6a30d38f20928b1051870010834244e661969b8218a351559771d79f97ffe7d35db7c31cb3b2dbafa29aab34e3cc24a2c81461c40420c09529d365a6d88628e05565d475e7dc926fffd76df4c72cf0b6ebeca6aae84934118a382179f71d69b619597515cb3c31bafb2daaba299a7925db7d35fc703f0810c610838524b28d4d04528e08627dc75e6d865a5d4556cf0c72becb6eae8a6a9e4966df4d76fff20918034c04b0831051ca4114938218a371d79f61969b515597c31cb3b2dbafa29aab9259a7d35db70fffc01470812c418a3c920c4524d08628e075e7dc65a6d85565d4c72cf0b6ebeca6aae89669e4d76df4184fff0450020ce28f1c82c95975154934118a382179f71d69b619bafb2daaba299a7925db7d35cb3c312820c7fcf1bf30900134e1055d45564d04528e08627dc75e6d865abecb6eae8a6a9e4966df4d76cf0c721401c1fff1032423cd20630e5155974114938218a371d79f61969bb2dbafa29aab9259a7d35db7c31cb308b0431fffc414020e30f3465565d44524d08628e075e7dc65a6d8b6ebeca6aae89669e4d76df4c72cf0101142003fff34f1c628c38b69b6195975154934118a382179f71daaba299a7925db7d35cb3c31bafb2d04328b206149fcd33f3803c26d865a5d45564d04528e08627dc75eae8a6a9e4966df4d76cf0c72becb6e2cf3840cd045fff24c00a08861969b5155974114938218a371d79fa29aab9259a7d35db7c31cb3b2dbaf00c08e2441ca23ffcb04d0cf65a6d85565d44524d08628e075e7dca6aae89669e4d76df4c72cf0b6ebec1c818d3822803ccfff2c324179f71d69b6195975154934118a38219a7925db7d35cb3c31bafb2daaba2934624830b3c738a042fc417f7dc75e6d865a5d45564d04528e08629e4966df4d76cf0c72becb6eae8a6a24510a3cc2ce001348fff18771d79f61969b5155974114938218a39259a7d35db7c31cb3b2dbafa29aab2092c634e30f2870c017ffc475e7dc65a6d85565d44524d08628e09669e4d76df4c72cf0b6ebeca6aae830a3c510838d0832c9187fff
def ac : Nat := 0xfe387fbafb2d9a7925cb3c31aaba29da0d6208300118710528b20938f30d49341159751569b61979f71dfff821becb6e9e4966cf0c72ae8a6a8b48f50c00421c41462c824a3cc34e4d04525d45566d865a7dc75e8fffe2b2dbaf9259a7c31cb3a29aab87783400108310518720928b30d38f41149351559761969b71d79f8a0fffb6ebec9669e4c72cf0a6aae8de1da30420c01461c424a2c834e3cc4524d05565d465a6d875e7dc9a7925fdf77faaba29db7d35bafb2d38f30dc9cc5e08300118710528b2098a382149341159751569b6199e4966fff71dae8a6adf4d76becb6e3cc34e7b07f10c00421c41462c824a8e08624d04525d45566d865a9259a77fffdea29aabd35db7b2dbaf30d38f77373000108310518720928b8218a341149351559761969b9669e479cfffa6aae8d76df4b6ebec34e3cccddc9f0420c01461c424a2c88628e04524d05565d465a6d8aaba29db7d35fdb67f9a7925cb3c3128b20938f30db98b5a08300118710579f71d8a3821493411597515ae8a6adf4d76fff6199e4966cf0c722c824a3cc34e6ac6ed0c00421c41467dc75e8e08624d04525d4556a29aabd35db76fffda9259a7c31cb320928b30d38f66f62c00108310518771d79f8218a3411493515597a6aae8d76df4698fff9669e4c72cf024a2c834e3ccbd9b9b0420c01461c475e7dc8628e04524d05565d4bafb2d9a7925cb3c31fd757fdb7d3518710528b20938f30da94a5608300169b61979f71d8a3821493411becb6e9e4966cf0c72fff515df4d761c41462c824a3cc34e5a85e90c00426d865a7dc75e8e08624d0452b2dbaf9259a7c31cb35fffd6d35db710518720928b30d38f56b52800108361969b71d79f8218a3411493b6ebec9669e4c72cf0594fffd76df41461c424a2c834e3ccad5a970420c065a6d875e7dc8628e04524d0cb3c31aaba29db7d35bafb2dfd347f08300118710528b20938f30d99095259751569b61979f71d8a3821cf0c72ae8a6adf4d76becb6efff4110c00421c41462c824a3cc34e4a44e55d45566d865a7dc75e8e0862c31cb3a29aabd35db7b2dbaf4fffd200108310518720928b30d38f46742451559761969b71d79f8218a3c72cf0a6aae8d76df4b6ebec490fff0420c01461c424a2c834e3cc9d19935565d465a6d875e7dc8628e0da18b738f30d28b209187105083001ff5d3f69b61949341179f71d597515cb3c31bafb2daaba299a7925875d203cc34e2c824a1c41460c0042fffdf66d865a4d04527dc75e5d4556cf0c72becb6eae8a6a9e49668348f630d38f20928b105187001083d7fff761969b41149371d79f515597c31cb3b2dbafa29aab9259a7d62de334e3cc24a2c81461c40420c0d36fff65a6d84524d075e7dc5565d4c72cf0b6ebeca6aae89669e4083001c9d7b338f30d28b209187105493411ff1c3f5975158a382169b619bafb2daaba299a7925db7d350c0042771c1c3cc34e2c824a1c41464d0452fffcf25d45568e08626d865abecb6eae8a6a9e4966df4d760010837307f230d38f20928b105187411493c7fff35155978218a361969bb2dbafa29aab9259a7d35db70420c0c5ecdf34e3cc24a2c81461c44524d0c32fff5565d48628e065a6d8b6ebeca6aae89669e4d76df4187105083001b996af38f30d28b2095975158a3821fedb3f49341179f71daaba299a7925db7d35cb3c311c41460c004266db183cc34e2c824a5d45568e0862fffbee4d04527dc75eae8a6a9e4966df4d76cf0c7210518700108362c6ee30d38f20928b5155978218a3b7ffef41149371d79fa29aab9259a7d35db7c31cb31461c40420c0b5abdb34e3cc24a2c85565d48628e0b2efff4524d075e7dca6aae89669e4d76df4c72cf028b209187105083001a955ab38f30d69b61949341179f71dfe9a3f8a38219a7925db7d35cb3c31bafb2d2c824a1c41460c0042569a143cc34e6d865a4d04527dc75efffaea8e08629e4966df4d76cf0c72becb6e20928b1051870010835285ea30d38f61969b41149371d79fa7ffeb8218a39259a7d35db7c31cb3b2dbaf24a2c81461c40420c0a56ad734e3cc65a6d84524d075e7dca2afff8628e09669e4d76df4c72cf0b6ebec38f30d28b2091871050830019914a779f71d5975158a382169b619fe593fdb7d35cb3c31bafb2daaba293cc34e2c824a1c41460c00424659107dc75e5d45568e08626d865afff9e6df4d76cf0c72becb6eae8a6a30d38f20928b1051870010834244e671d79f5155978218a361969b97ffe7d35db7c31cb3b2dbafa29aab34e3cc24a2c81461c40420c09529d375e7dc5565d48628e065a6d8926fffd76df4c72cf0b6ebeca6aae84934118a382179f71d69b619597515cb3c31bafb2daaba299a7925db7d35fc503f0810c638810724b28d4d04528e08627dc75e6d865a5d4556cf0c72becb6eae8a6a9e4966df4d76fff24818030d04b0831051ca4114938218a371d79f61969b515597c31cb3b2dbafa29aab9259a7d35db70fffc01c40812852c63c920c4524d08628e075e7dc65a6d85565d4c72cf0b6ebeca6aae89669e4d76df4106fff0450020cf28e1c82c95975154934118a382179f71d69b619bafb2daaba299a7925db7d35cb3c312820c7fcf1bf30900134e1055d45564d04528e08627dc75e6d865abecb6eae8a6a9e4966df4d76cf0c72140101fff1c33423c920630e5155974114938218a371d79f61969bb2dbafa29aab9259a7d35db7c31cb30840433bffc52c01c830f3465565d44524d08628e075e7dc65a6d8b6ebeca6aae89669e4d76df4c72cf01811c2003fff14434f28c38b69b6195975154934118a382179f71daaba299a7925db7d35cb3c31bafb2d04318530d20bfca27f3803c26d865a5d45564d04528e08627dc75eae8a6a9e4966df4d76cf0c72becb6e38d2843c2140fff20c2c124361969b5155974114938218a371d79fa29aab9259a7d35db7c31cb3b2dbaf00c08e1082c727ffca04d0cf65a6d85565d44524d08628e075e7dca6aae89669e4d76df4c72cf0b6ebec1cb3060c904e3cdfff08a00879f71d69b6195975154934118a38219a7925db7d35cb3c31bafb2daaba292473cb28634c20e042fc417f7dc75e6d865a5d45564d04528e08629e4966df4d76cf0c72becb6eae8a6a2c814a24c3c400138dfff18771d79f61969b5155974114938218a39259a7d35db7c31cb3b2dbafa29aab20a2c934738f18c0c017ffc475e7dc65a6d85565d44524d08628e09669e4d76df4c72cf0b6ebeca6aae834920f14e10a08330b187fff
def cb : Nat := 0xfe383f9a7925aaba29bafb2dcb3c31d748a108300118710528b20938f30d49341159751569b61979f71dfff8a19e4966ae8a6abecb6ecf0c72de08f40c00421c41462c824a3cc34e4d04525d45566d865a7dc75e83ffe29259a7a29aabb2dbafc31cb3863df600108310518720928b30d38f41149351559761969b71d79f8e1fff9669e4a6aae8b6ebecc72cf0835da20420c01461c424a2c834e3cc4524d05565d465a6d875e7dcbafb2dfdf73fdb7d359a7925aaba2938f30dc7079d08300118710528b2098a382149341159751569b619becb6efff79ddf4d769e4966ae8a6a3cc34ecdc7f00c00421c41462c824a8e08624d04525d45566d865ab2dbaf73ffded35db79259a7a29aab30d38f75fcf200108310518720928b8218a341149351559761969bb6ebec7ddfffd76df49669e4a6aae834e3cc731c9e0420c01461c424a2c88628e04524d05565d465a6d89a7925aaba29fdb63fcb3c31db7d3528b20938f30db6c69908300118710579f71d8a38214934115975159e4966ae8a6afff699cf0c72df4d762c824a3cc34ebd86ec0c00421c41467dc75e8e08624d04525d45569259a7a29aab63ffdac31cb3d35db720928b30d38f65bbee00108310518771d79f8218a34114935155979669e4a6aae86d9fffc72cf0d76df424a2c834e3cc62db9a0420c01461c475e7dc8628e04524d05565d4cb3c31db7d359a7925fd753fbafb2d18710528b20938f30da6859508300169b61979f71d8a3821493411cf0c72df4d769e4966fff595becb6e1c41462c824a3cc34ead45e80c00426d865a7dc75e8e08624d0452c31cb3d35db79259a753ffd6b2dbaf10518720928b30d38f557aea00108361969b71d79f8218a3411493c72cf0d76df49669e45d5fffb6ebec1461c424a2c834e3cc529a960420c065a6d875e7dc8628e04524d0aaba29bafb2dcb3c31db7d35fd343f08300118710528b20938f30d96449159751569b61979f71d8a3821ae8a6abecb6ecf0c72df4d76fff4910c00421c41462c824a3cc34e9d04e45d45566d865a7dc75e8e0862a29aabb2dbafc31cb3d35db743ffd200108310518720928b30d38f4539e651559761969b71d79f8218a3a6aae8b6ebecc72cf0d76df44d1fff0420c01461c424a2c834e3cc4259925565d465a6d875e7dc8628e0d3786038f30d28b209187105083001ff6d7f49341159751569b61979f71dcb3c31bafb2daaba299a7925d608f63cc34e2c824a1c41460c0042fffd374d04525d45566d865a7dc75ecf0c72becb6eae8a6a9e49668b4de330d38f20928b105187001083dbfff541149351559761969b71d79fc31cb3b2dbafa29aab9259a7862db534e3cc24a2c81461c40420c0d37fff4524d05565d465a6d875e7dcc72cf0b6ebeca6aae89669e4083001c3375c38f30d28b20918710569b619ff2c7f8a3821493411597515bafb2daaba299a7925db7d350c0042c5c7f23cc34e2c824a1c41466d865afffc338e08624d04525d4556becb6eae8a6a9e4966df4d760010837b0cdf30d38f20928b10518761969bcbfff18218a3411493515597b2dbafa29aab9259a7d35db70420c075ecb134e3cc24a2c81461c465a6d8c33fff8628e04524d05565d4b6ebeca6aae89669e4d76df4187105083001b2f65838f30d28b209493411597515feeb7f79f71d8a3821aaba299a7925db7d35cb3c311c41460c0042b586ee3cc34e2c824a4d04525d4556fffb2f7dc75e8e0862ae8a6a9e4966df4d76cf0c721051870010836acbdb30d38f20928b411493515597bbffed71d79f8218a3a29aab9259a7d35db7c31cb31461c40420c065abad34e3cc24a2c84524d05565d4b2ffff75e7dc8628e0a6aae89669e4d76df4c72cf028b209187105083001a2b55438f30d79f71d8a3821493411feaa7f69b6199a7925db7d35cb3c31bafb2d2c824a1c41460c0042a545ea3cc34e7dc75e8e08624d0452fffa2b6d865a9e4966df4d76cf0c72becb6e20928b1051870010835a8ad730d38f71d79f8218a3411493abffe961969b9259a7d35db7c31cb3b2dbaf24a2c81461c40420c0556aa934e3cc75e7dc8628e04524d0a2bfff65a6d89669e4d76df4c72cf0b6ebec38f30d28b20918710508300192745059751569b61979f71d8a3821fe697fdb7d35cb3c31bafb2daaba293cc34e2c824a1c41460c00429504e65d45566d865a7dc75e8e0862fff927df4d76cf0c72becb6eae8a6a30d38f20928b1051870010834a49d351559761969b71d79f8218a39bffe5d35db7c31cb3b2dbafa29aab34e3cc24a2c81461c40420c04529a55565d465a6d875e7dc8628e0927fffd76df4c72cf0b6ebeca6aae84934118a382179f71d69b619597515cb3c31bafb2daaba299a7925db7d35fc603f08b0c110828c3491c54d04528e08627dc75e6d865a5d4556cf0c72becb6eae8a6a9e4966df4d76fff1851010020cc3c91cb20a4114938218a371d79f61969b515597c31cb3b2dbafa29aab9259a7d35db70fffc404638020708a2c524f4524d08628e075e7dc65a6d85565d4c72cf0b6ebeca6aae89669e4d76df4005fff0c204e2c41c624828d5975154934118a382179f71d69b619bafb2daaba299a7925db7d35cb3c31189047fc30bf34e00510f3085d45564d04528e08627dc75e6d865abecb6eae8a6a9e4966df4d76cf0c722c01c2fff10504330d2063ce5155974114938218a371d79f61969bb2dbafa29aab9259a7d35db7c31cb30810ce17ffc728b1803cd10c5565d44524d08628e075e7dc65a6d8b6ebeca6aae89669e4d76df4c72cf00443831c0fff14f24228c34669b6195975154934118a382179f71daaba299a7925db7d35cb3c31bafb2d10f28b24d143fc123f3003826d865a5d45564d04528e08627dc75eae8a6a9e4966df4d76cf0c72becb6e3031013872cffff34800a08961969b5155974114938218a371d79fa29aab9259a7d35db7c31cb3b2dbaf28220034c1c627ffcf04e0cb65a6d85565d44524d08628e075e7dca6aae89669e4d76df4c72cf0b6ebec20c0860052893cdfff3832c179f71d69b6195975154934118a38219a7925db7d35cb3c31bafb2daaba293472c91883ca30004efc417f7dc75e6d865a5d45564d04528e08629e4966df4d76cf0c72becb6eae8a6a24b1483c434c00a383fff18771d79f61969b5155974114938218a39259a7d35db7c31cb3b2dbafa29aab1c824a30f18d3820cb17ffc475e7dc65a6d85565d44524d08628e09669e4d76df4c72cf0b6ebeca6aae814a3cd20e3040892c1187fff
def s (a : Nat) := 4*(a/4) + (a+1)%4
def j (a : Nat) := 4*(a/4) + (a+3)%4
def val (w a b : Nat) := (w >>> (6*(56*a+b))) % 64
def labels := List.range 56
def check (a b : Nat) :=
  let x := val ab a b
  let y := val ac a b
  let z := val cb a b
  if a==b || s a==b then x==63 && y==63 && z==63
  else x<56 && y<56 && z<56 &&
    val ac a x == b && val cb x b == a &&
    val ab a y == b && val ab z b == a
def perm (a : Nat) :=
  s a < 56 && j a < 56 && s (j a)==a && j (s a)==a && s a != a && s (s a) != a
def pair (z b : Nat) :=
  let a := val cb b z
  a<56 && val ab a b == z
def sixAt (z : Nat) :=
  let t := s z
  let p := j z
  let k := val cb t z
  let b := s (s k)
  k == 4+2*(z%2) && val ab k z == t &&
    val ab p (s k) == t && val ab p t == s k && val ab (s k) t == p &&
    val ab z b == p && val ab z p == b && val ab b p == z &&
    (labels.filter (pair z)).length == 52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem certificate : (labels.all perm &&
    labels.all (fun a => labels.all (check a)) && (List.range 4).all sixAt) = true := by
  decide +kernel
end Witness

end S867

#print axioms S867.Table.inj
#print axioms S867.Table.ji
#print axioms S867.Table.abE
#print axioms S867.Table.acE
#print axioms S867.Table.bcE
#print axioms S867.Table.hb
#print axioms S867.Table.subsetBound
#print axioms S867.Table.apart
#print axioms S867.Table.neigh
#print axioms S867.Table.nodup
#print axioms S867.Table.saturated
#print axioms S867.Table.seed
#print axioms S867.Table.join
#print axioms S867.Table.right
#print axioms S867.Table.aligned
#print axioms S867.Table.shorter
#print axioms S867.Table.shift
#print axioms S867.Table.clean
#print axioms S867.Table.half
#print axioms S867.Table.fromSteps
#print axioms S867.Table.orbit
#print axioms S867.Table.splitOrbit
#print axioms S867.Table.avoid
#print axioms S867.Table.rotate
#print axioms S867.Table.prev3
#print axioms S867.Table.prev2
#print axioms S867.Table.prevNext
#print axioms S867.Table.blocked
#print axioms S867.Table.moveTwo
#print axioms S867.Table.noReturn
#print axioms S867.Table.noBackLink
#print axioms S867.Table.blockEntry
#print axioms S867.Table.noFirst
#print axioms S867.Table.paid
#print axioms S867.Table.crossStage
#print axioms S867.Table.uniqueCharge
#print axioms S867.Table.familyBounds
#print axioms S867.Table.evenBounds
#print axioms S867.Flag.first
#print axioms S867.Flag.second
#print axioms S867.Flag.apart
#print axioms S867.Flag.diffRow
#print axioms S867.Flag.position
#print axioms S867.Flag.name
#print axioms S867.Flag.outside
#print axioms S867.Flag.rowUnique
#print axioms S867.Flag.nextRow
#print axioms S867.Flag.meetRow
#print axioms S867.Flag.Wcell
#print axioms S867.Flag.Ucell
#print axioms S867.Flag.Wu
#print axioms S867.Flag.Uv
#print axioms S867.Flag.inCol
#print axioms S867.Flag.inRow
#print axioms S867.Flag.sigmaEdge
#print axioms S867.Flag.backEdge
#print axioms S867.Flag.exactEdge
#print axioms S867.Flag.backSigma
#print axioms S867.Flag.sigmaBack
#print axioms S867.Flag.noFix
#print axioms S867.Flag.ends
#print axioms S867.Flag.next
#print axioms S867.Flag.previous
#print axioms S867.Flag.stepUnique
#print axioms S867.Flag.prevUnique
#print axioms S867.Flag.labelUnique
#print axioms S867.Flag.cover
#print axioms S867.Flag.lower
#print axioms S867.Flag.disjoint
#print axioms S867.Flag.level
#print axioms S867.Flag.deep
#print axioms S867.Flag.distinctTen
#print axioms S867.Flag.embedding
#print axioms S867.Flag.parent
#print axioms S867.Flag.forget
#print axioms S867.Flag.onlyParent
#print axioms S867.Flag.dualH
#print axioms S867.Flag.dualV
#print axioms S867.Flag.adjacentExists
#print axioms S867.Flag.reverseArc
#print axioms S867.Flag.reverseCharacterization
#print axioms S867.Flag.shared
#print axioms S867.Flag.forceEight
#print axioms S867.Flag.realized
#print axioms S867.Flag.sparse
#print axioms S867.Flag.onePosition
#print axioms S867.Flag.twoOrbits
#print axioms S867.Flag.uniqueMeet
#print axioms S867.Flag.branchMeet
#print axioms S867.Flag.expandPair
#print axioms S867.Flag.atVPair
#print axioms S867.Flag.atUPair
#print axioms S867.Flag.crossClaw
#print axioms S867.Witness.certificate
