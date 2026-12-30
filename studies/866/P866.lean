import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace S866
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
def V (x : X) := ∀ {a b c}, T.E a b c → (a=x ∨ c=x) → T.s c≠a → T.E c b a
def W (x : X) := ∀ {a b c}, T.E a b c → (T.s a=x ∨ b=x) →
    T.s (T.s a)≠b → T.E (T.j b) (T.s a) c

theorem hf {k z : X} (p : T.E k z (T.s z)) (h : T.H (T.s z)) :
    T.E k (T.s z) (T.s (T.s z)) := by
  obtain ⟨d,q⟩ := (T.ab _ _).mpr (T.acE p)
  have e : T.s (T.s z)=d := by
    apply Classical.byContradiction;intro ne
    exact (T.bcE q).2 (congrArg T.s (T.ub (h q (.inl rfl) ne) p))
  exact e.symm ▸ q
theorem hb {k z : X} (p : T.E k z (T.s z)) (h : T.H z) : T.E k (T.j z) z := by
  obtain ⟨d,q⟩ := (T.ac _ _).mpr (T.abE p)
  have e : T.s d=z := by
    apply Classical.byContradiction;intro ne
    have m := T.uc (h q (.inr rfl) ne) p
    exact (T.bcE q).2 m.symm
  have eq : d=T.j z := T.inj (e.trans (T.sj z).symm)
  exact eq ▸ q
theorem vf {k z : X} (p : T.E (T.s z) k z) (h : T.V z) : T.E z k (T.j z) := by
  obtain ⟨d,q⟩ := (T.ab _ _).mpr ⟨Ne.symm (T.bcE p).1,(T.bcE p).2⟩
  have e : T.s d=z := by
    apply Classical.byContradiction;intro ne
    exact (T.acE q).2 (T.ua p (h q (.inl rfl) ne))
  have eq : d=T.j z := T.inj (e.trans (T.sj z).symm)
  exact eq ▸ q
theorem vb {k z : X} (p : T.E (T.s z) k z) (h : T.V (T.s z)) :
    T.E (T.s (T.s z)) k (T.s z) := by
  obtain ⟨d,q⟩ := (T.bc _ _).mpr ⟨Ne.symm (T.abE p).1,(T.abE p).2⟩
  have e : T.s (T.s z)=d := by
    apply Classical.byContradiction;intro ne
    exact (T.acE q).2 (congrArg T.s (T.uc (h q (.inr rfl) ne) p))
  exact e.symm ▸ q
theorem wb {a c : X} (p : T.E a (T.s (T.s a)) c) (h : T.W (T.s a)) :
    T.E (T.j a) (T.s a) c := by
  obtain ⟨d,q⟩ := (T.bc (T.s a) c).mpr ⟨(T.acE p).2,fun e =>
    (T.acE p).1 (T.inj e.symm)⟩
  have e : T.s (T.s d)=T.s a := by
    apply Classical.byContradiction;intro ne
    have m := h q (.inr rfl) ne
    rw [T.js] at m
    exact (T.abE q).1 (T.inj (T.ub m p))
  have eq : d=T.j a := T.inj ((T.inj e).trans (T.sj a).symm)
  exact eq ▸ q


def Zero := ∀ z, T.s (T.s z)≠z
def Four (z : X) := T.s (T.s (T.s (T.s z)))=z
theorem seed (n : T.Zero) (z : X) : ∃ k, T.E k z (T.s z) :=
  (T.bc _ _).mpr ⟨Ne.symm (T.nf z), n z⟩

-- H,V at the two consecutive labels prepare the same set of witnesses.
theorem bridge {k z : X} (p : T.E k z (T.s z)) (h : T.H z) (v : T.V z)
    (g : T.H (T.s z)) (u : T.V (T.s z)) :
    T.E z (T.j z) k ∧ T.E (T.s z) k z ∧ T.E z k (T.j z) ∧
    T.E (T.s (T.s z)) k (T.s z) ∧ T.E (T.s (T.s z)) (T.s z) k := by
  have l := T.hb p h
  have r := T.hf p g
  have m := v l (.inr rfl) (Ne.symm (T.acE p).1)
  have f := u p (.inr rfl) (Ne.symm (T.acE r).1)
  have b := h f (.inl rfl) (Ne.symm (T.acE p).1)
  have a := T.vb b u
  exact ⟨m,b,T.vf b v,a,g a (.inr rfl) (T.acE p).2⟩

-- Local pattern 04578, translated by -4. No restriction on the orbit length.
theorem locate {k z : X} (p : T.E k z (T.s z)) (h : T.H z) (v : T.V z)
    (g : T.H (T.s z)) (u : T.V (T.s z)) (f : T.W (T.j z)) : T.Four z ∧ T.s (T.s k)=k := by
  obtain ⟨m,b,_,a,d⟩ := T.bridge p h v g u
  have l := T.hb p h
  by_cases e : T.s (T.s z)=T.j z
  · have q := f l (.inr rfl) (by
      intro y;exact (T.abE p).1 (T.inj (T.inj (y.trans e.symm))))
    have y := congrArg T.j e
    rw [T.js] at y
    rw [← y] at q
    exact False.elim (T.nf k (T.ub q b))
  have q := f m (.inr rfl) e
  have eq := T.ua q d
  have s2 := T.hf p g
  have r := f l (.inr rfl) (by
    intro y
    have ej := congrArg T.j y
    rw [T.js,eq] at ej
    exact (T.acE p).1 (T.inj ej))
  rw [eq] at r
  have r' := h r (.inr rfl) (by
    intro y;exact (T.acE s2).1 (T.inj (T.inj (y.trans (by
      have aux := congrArg T.s (congrArg T.s eq)
      rw [T.sj,T.sj] at aux
      exact aux))))
    )
  have eq2 := congrArg T.s eq
  rw [T.sj] at eq2
  have eq4 := congrArg T.s eq2
  rw [T.sj] at eq4
  have r'' : T.E (T.s (T.s z)) (T.s (T.s (T.s (T.s z)))) (T.s k) := by
    rw [← eq4];exact r'
  have w := T.wb r'' (by rw [← eq2];exact f)
  rw [T.js,← eq2] at w
  have y := f a (.inl eq2.symm) (by rw [← eq4];exact Ne.symm (T.abE p).1)
  rw [← eq2] at y
  have j := u y (.inr rfl) (by
    intro e'
    have c := congrArg T.s e'
    rw [T.sj,← eq2] at c
    exact (T.abE l).1 c.symm)
  exact ⟨eq4.symm,(congrArg T.s (T.uc w j)).trans (T.sj k)⟩

theorem five (n : T.Zero) (z : X) (h : T.H z) (v : T.V z)
    (g : T.H (T.s z)) (u : T.V (T.s z)) (f : T.W (T.j z)) : False := by
  obtain ⟨k,p⟩ := T.seed n z
  exact n k (T.locate p h v g u f).2

-- Consecutive positions 01234 can all be clean only on a four-cycle.
theorem consecutive (n : T.Zero) (z : X) (h : T.H z) (v : T.V z)
    (g : T.H (T.s z)) (u : T.V (T.s z)) (f : T.W (T.s z)) : T.Four z := by
  obtain ⟨k,p⟩ := T.seed n z
  obtain ⟨m,_,a,_,d⟩ := T.bridge p h v g u
  have s2 := T.hf p g
  have r := f s2 (.inr rfl) (by intro y;exact (T.abE p).2 (T.inj y))
  rw [T.js] at r
  by_cases e : T.s (T.s z)=T.j z
  · rw [e] at r;exact False.elim (T.nf k (T.ub r a))
  have eq := T.ua (f m (.inl rfl) e) d
  have aux := congrArg T.s (congrArg T.s eq)
  rw [T.sj,T.sj] at aux
  exact aux.symm

-- 01567, translated by two slots.
theorem separated (n : T.Zero) (z : X) (f : T.W (T.s z)) (g : T.H (T.s z))
    (u : T.V (T.s (T.s z))) (b : T.W (T.s (T.s (T.s z))))
    (h : T.H (T.s (T.s (T.s z)))) : T.Four z := by
  obtain ⟨k,p⟩ := T.seed n z
  have l := T.hf p g
  have r := f l (.inr rfl) (by intro y;exact (T.abE p).2 (T.inj y))
  rw [T.js] at r
  have neq : T.s (T.s (T.s z))≠k := by
    intro e;subst k
    have x := T.vf l u
    rw [T.js] at x
    exact (T.bcE x).1 rfl
  have q := u l (.inr rfl) neq
  by_cases e : T.s (T.s (T.s z))=z
  · have r' : T.E (T.s (T.s (T.s z))) (T.s k) (T.s (T.s z)) := by
      rw [e]
      exact r
    have x := T.vf r' u
    rw [T.js] at x
    have w := g q (.inl rfl) (Ne.symm (T.acE l).1)
    exact False.elim (T.nf k (T.ub x w))
  have a := u r (.inr rfl) e
  have d := b a (.inl rfl) (fun eq => neq (T.inj eq))
  rw [T.js] at d
  apply Classical.byContradiction
  intro bad
  exact n (T.s z) (T.uc (h d (.inl rfl) bad) p)


-- Move the root to the next branch. This uses the same underlying triples.
def turn : Table X where
  s := T.s
  j := T.j
  sj := T.sj
  js := T.js
  nf := T.nf
  E a b c := T.E (T.j b) c a
  ab a b := by
    rw [T.ac,T.sj]
    exact ⟨fun p => ⟨Ne.symm p.2,fun e => p.1 ((congrArg T.j e.symm).trans (T.js _))⟩,
      fun p => ⟨fun e => p.2 ((congrArg T.s e.symm).trans (T.sj _)),Ne.symm p.1⟩⟩
  ac a c := by
    constructor
    · rintro ⟨b,h⟩;exact ⟨Ne.symm (T.bcE h).1,(T.bcE h).2⟩
    · intro p;obtain ⟨d,r⟩ := (T.bc _ _).mpr ⟨Ne.symm p.1,p.2⟩
      exact ⟨T.s d,by rw [T.js];exact r⟩
  bc b c := by
    rw [T.ab,T.sj]
    exact ⟨fun p => ⟨p.2,fun e => p.1 ((congrArg T.j e.symm).trans (T.js _))⟩,
      fun p => ⟨fun e => p.2 ((congrArg T.s e.symm).trans (T.sj _)),p.1⟩⟩
  ua h k := T.uc h k
  ub h k := T.ji (T.ua h k)
  uc h k := T.ub h k

theorem hturn {z : X} (h : T.W z) : T.turn.H z := by
  intro a b c p e n
  change T.E (T.j b) c a at p
  have q := h p (by rw [T.sj];exact e) (by rw [T.sj];exact n)
  rw [T.sj] at q;exact q
theorem vturn {z : X} (h : T.H z) : T.turn.V z := by
  intro a b c p e n
  exact h (a:=T.j b) p e.symm n
theorem wturn {z : X} (h : T.V z) : T.turn.W (T.s z) := by
  intro a b c p e n
  change T.s a=T.s z ∨ b=T.s z at e
  have q := h (a:=T.j b) (b:=c) (c:=a) p
    (e.elim (fun y => Or.inr (T.inj y)) (fun y => Or.inl ((congrArg T.j y).trans (T.js _))))
    (fun y => n ((congrArg T.s y).trans (T.sj _)))
  change T.E (T.j (T.s a)) c (T.j b);rw [T.js];exact q
theorem h2 {z : X} (h : T.V z) : T.turn.turn.H (T.s z) :=
  T.turn.hturn (T.wturn h)
theorem v2 {z : X} (h : T.W z) : T.turn.turn.V z := T.turn.vturn (T.hturn h)
theorem w2 {z : X} (h : T.H z) : T.turn.turn.W (T.s z) :=
  T.turn.wturn (T.vturn h)


inductive Place (X : Type) where
  | h : X → Place X
  | v : X → Place X
  | w : X → Place X

def pos : Place X → X
  | .h z | .v z | .w z => z
def tick : Place X → Place X
  | .h z => .v z
  | .v z => .w (T.s z)
  | .w z => .h z
def good : Place X → Prop
  | .h z => T.H z
  | .v z => T.V z
  | .w z => T.W z
def run (p : Place X) : Nat → Place X
  | 0 => p
  | k+1 => T.tick (run p k)
def Q (p : Place X) (k : Nat) := T.good (T.run p k)
theorem rotateFour (z : X) : T.Four (T.s z) ↔ T.Four z :=
  ⟨fun e => T.inj e,fun e => congrArg T.s e⟩
theorem p04578 (n : T.Zero) (p : Place X)
    (a : T.Q p 0) (b : T.Q p 4) (c : T.Q p 5) (d : T.Q p 7) (e : T.Q p 8) : False := by
  cases p with
  | h y =>
    apply T.turn.turn.five n (T.s (T.s y)) (T.h2 b) (T.v2 c) (T.h2 d) (T.v2 e)
    change T.turn.turn.W (T.j (T.s (T.s y)))
    rw [T.js];exact T.w2 a
  | v y =>
    apply T.turn.five n (T.s (T.s y)) (T.hturn b) (T.vturn c) (T.hturn d) (T.vturn e)
    change T.turn.W (T.j (T.s (T.s y)))
    rw [T.js];exact T.wturn a
  | w y =>
    apply T.five n (T.s y) b c d e
    rw [T.js];exact a
theorem p01234 (n : T.Zero) (p : Place X)
    (a : T.Q p 0) (b : T.Q p 1) (c : T.Q p 2) (d : T.Q p 3) (e : T.Q p 4) :
    T.Four (pos p) := by
  cases p with
  | h z => exact T.consecutive n z a b d e c
  | v z => exact (T.rotateFour z).mp
                 (T.turn.turn.consecutive n (T.s z) (T.h2 a) (T.v2 b) (T.h2 d) (T.v2 e) (T.w2 c))
  | w z => exact T.turn.consecutive n z (T.hturn a) (T.vturn b)
                 (T.hturn d) (T.vturn e) (T.wturn c)
theorem p01567 (n : T.Zero) (p : Place X)
    (a : T.Q p 0) (b : T.Q p 1) (c : T.Q p 5) (d : T.Q p 6) (e : T.Q p 7) :
    T.Four (pos p) := by
  cases p with
  | h y => exact T.turn.turn.separated n y (T.w2 a) (T.h2 b) (T.v2 c) (T.w2 d) (T.h2 e)
  | v y => exact T.turn.separated n y (T.wturn a) (T.hturn b) (T.vturn c) (T.wturn d) (T.hturn e)
  | w y =>
    have m := T.separated n (T.j y)
    rw [T.sj] at m
    have f := (T.rotateFour (T.j y)).mpr (m a b c d e)
    rw [T.sj] at f;exact f

theorem fourTick (p : Place X) : T.Four (pos (T.tick p)) ↔ T.Four (pos p) := by
  cases p with
  | h z => exact Iff.rfl
  | w z => exact Iff.rfl
  | v z => exact T.rotateFour z
theorem lap (p : Place X) (f : T.Four (pos p)) : T.run p 12=p := by
  cases p <;> simp only [run,tick,Four,pos] at * <;> rw [f]
theorem shift (p : Place X) (k : Nat) : T.run (T.tick p) k=T.run p (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg T.tick ih


def hasGap (a b c d e : Bool) : Bool := a || b || c || d || e
def potential (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Nat :=
  let r := 1*b0.toNat + 2*b1.toNat + 4*b2.toNat + 8*b3.toNat + 16*b4.toNat + 32*b5.toNat + 64*b6.toNat + 128*b7.toNat
  (25022362156843161022019400402194575362949106053907365175877065179202721984508693242053859521229383704078251658035412547967364366968209104326328158532079917014544560672527020837013049601198950551237826545911845929538721389889538340 >>> (3*r)) % 8

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
theorem transition : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
    hasGap b0 b4 b5 b7 b8 → hasGap b0 b1 b2 b3 b4 → hasGap b0 b1 b5 b6 b7 →
    1 + potential b1 b2 b3 b4 b5 b6 b7 b8 ≤
      3*b0.toNat + potential b0 b1 b2 b3 b4 b5 b6 b7 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem ring12 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool,
    (hasGap b0 b4 b5 b7 b8) → (hasGap b1 b5 b6 b8 b9) → (hasGap b2 b6 b7 b9 b10) → (hasGap b3 b7 b8 b10 b11) → (hasGap b4 b8 b9 b11 b0) → (hasGap b5 b9 b10 b0 b1) →
    (hasGap b6 b10 b11 b1 b2) → (hasGap b7 b11 b0 b2 b3) → (hasGap b8 b0 b1 b3 b4) → (hasGap b9 b1 b2 b4 b5) → (hasGap b10 b2 b3 b5 b6) → (hasGap b11 b3 b4 b6 b7) →
    4 ≤ b0.toNat+b1.toNat+b2.toNat+b3.toNat+b4.toNat+b5.toNat+b6.toNat+b7.toNat+b8.toNat+b9.toNat+b10.toNat+b11.toNat := by decide +kernel


noncomputable def gap (p : Place X) : Bool := by
  classical
  exact if T.good p then false else true

theorem gapGood {p : Place X} (q : T.gap p=false) : T.good p := by
  classical
  apply Classical.byContradiction;intro bad
  simp [gap,bad] at q

theorem hit {a b c d e : Place X}
    (f : T.good a → T.good b → T.good c → T.good d → T.good e → False) :
    hasGap (T.gap a) (T.gap b) (T.gap c) (T.gap d) (T.gap e) := by
  apply Classical.byContradiction
  intro h
  simp [hasGap] at h
  exact f (T.gapGood h.1.1.1.1) (T.gapGood h.1.1.1.2) (T.gapGood h.1.1.2)
    (T.gapGood h.1.2) (T.gapGood h.2)
noncomputable def digit (p : Place X) (i : Nat) := T.gap (T.run p i)
theorem gap04578 (n : T.Zero) (p : Place X) :
    hasGap (T.digit p 0) (T.digit p 4) (T.digit p 5) (T.digit p 7) (T.digit p 8) :=
  T.hit (T.p04578 n p)
theorem gap01234 (n : T.Zero) (p : Place X) (h : ¬T.Four (pos p)) :
    hasGap (T.digit p 0) (T.digit p 1) (T.digit p 2) (T.digit p 3) (T.digit p 4) :=
  T.hit (fun a b c d e => h (T.p01234 n p a b c d e))
theorem gap01567 (n : T.Zero) (p : Place X) (h : ¬T.Four (pos p)) :
    hasGap (T.digit p 0) (T.digit p 1) (T.digit p 5) (T.digit p 6) (T.digit p 7) :=
  T.hit (fun a b c d e => h (T.p01567 n p a b c d e))
theorem tadd (p : Place X) (i j : Nat) :
    T.run (T.run p i) j=T.run p (i+j) := by
  induction j with
  | zero => rfl
  | succ j h => exact congrArg T.tick h
theorem around (p : Place X) (f : T.Four (pos p)) (i : Nat) :
    T.digit p (12+i)=T.digit p i := by
  unfold digit;rw [← T.tadd,T.lap p f]
theorem modular (p : Place X) (f : T.Four (pos p)) (i : Nat) :
    T.digit p i=T.digit p (i%12) := by
  by_cases k : i<12
  · rw [Nat.mod_eq_of_lt k]
  · have q : i=12+(i-12) := by omega
    have v := T.around p f (i-12)
    rw [← q] at v
    exact v.trans ((modular p f (i-12)).trans (by rw [show (i-12)%12=i%12 by omega]))
termination_by i
decreasing_by omega
theorem rotorGap (n : T.Zero) (p : Place X) (f : T.Four (pos p)) (i : Nat) :
    hasGap (T.digit p ((i+0)%12)) (T.digit p ((i+4)%12)) (T.digit p ((i+5)%12))
      (T.digit p ((i+7)%12)) (T.digit p ((i+8)%12)) := by
  rw [← T.modular p f,← T.modular p f,← T.modular p f,← T.modular p f,← T.modular p f]
  unfold digit
  simp only [← T.tadd]
  exact T.gap04578 n (T.run p i)


noncomputable def ledger (p : Place X) : Nat := by
  classical
  exact if T.Four (pos p) then
    3*(T.digit p 1).toNat+6*(T.digit p 2).toNat+9*(T.digit p 3).toNat+12*(T.digit p 4).toNat+15*(T.digit p 5).toNat+18*(T.digit p 6).toNat+21*(T.digit p 7).toNat+24*(T.digit p 8).toNat+27*(T.digit p 9).toNat+30*(T.digit p 10).toNat+33*(T.digit p 11).toNat
    else 12*potential (T.digit p 0) (T.digit p 1) (T.digit p 2) (T.digit p 3) (T.digit p 4) (T.digit p 5) (T.digit p 6) (T.digit p 7)
theorem budget (n : T.Zero) (p : Place X) :
    12+T.ledger (T.tick p) ≤ 36*(T.gap p).toNat + T.ledger p := by
  classical
  have step : ∀ i, T.digit (T.tick p) i=T.digit p (i+1) :=
    fun i => congrArg T.gap (T.shift p i)
  have eq : T.gap p=T.digit p 0 := rfl
  unfold ledger
  rw [T.fourTick]
  by_cases f : T.Four (pos p)
  · rw [if_pos f,if_pos f,eq]
    have h := ring12 (T.digit p 0) (T.digit p 1) (T.digit p 2) (T.digit p 3) (T.digit p 4) (T.digit p 5) (T.digit p 6) (T.digit p 7) (T.digit p 8) (T.digit p 9) (T.digit p 10) (T.digit p 11)
      (T.rotorGap n p f 0) (T.rotorGap n p f 1) (T.rotorGap n p f 2) (T.rotorGap n p f 3) (T.rotorGap n p f 4) (T.rotorGap n p f 5) (T.rotorGap n p f 6) (T.rotorGap n p f 7) (T.rotorGap n p f 8) (T.rotorGap n p f 9) (T.rotorGap n p f 10) (T.rotorGap n p f 11)
    have e : T.digit p 12=T.digit p 0 := T.around p f 0
    simp only [step,Nat.reduceAdd,e];omega
  · rw [if_neg f,if_neg f,eq]
    have h := transition (T.digit p 0) (T.digit p 1) (T.digit p 2) (T.digit p 3) (T.digit p 4) (T.digit p 5) (T.digit p 6) (T.digit p 7) (T.digit p 8)
      (T.gap04578 n p) (T.gap01234 n p f) (T.gap01567 n p f)
    simp only [step,Nat.reduceAdd];omega


theorem fromTurn {z : X} (h : T.turn.H z) : T.W z := by
  intro a b c p f n
  have e : T.turn.E c (T.s a) b := by
    change T.E (T.j (T.s a)) b c;rw [T.js];exact p
  exact h e f n
theorem fromTwo {z : X} (h : T.turn.turn.H (T.s z)) : T.V z := by
  intro a b c p f n
  have e : T.turn.E c (T.s a) b := by
    change T.E (T.j (T.s a)) b c;rw [T.js];exact p
  have m := T.turn.fromTurn h e (f.symm.imp (congrArg T.s) (congrArg T.s)) (fun q => n (T.inj q))
  change T.E (T.j (T.s c)) b (T.j (T.s a)) at m
  rw [T.js,T.js] at m;exact m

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
variable {α β : Type}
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
theorem nodup (R : Roster X) (z : X) (n : T.Zero) :
    (z::T.s z::T.j z::T.neighbours R z).Nodup := by
  classical
  have d : (T.neighbours R z).Nodup := R.nd.sublist List.filter_sublist
  simp only [List.nodup_cons,List.mem_cons,not_or,T.neigh]
  exact ⟨⟨Ne.symm (T.nf z), fun e => T.nf z ((congrArg T.s e).trans (T.sj z)),
      fun h => (T.apart h).1 rfl⟩,
    ⟨fun e => n z ((congrArg T.s e).trans (T.sj z)), fun h => (T.apart h).2.1 rfl⟩,
    fun h => (T.apart h).2.2 rfl,d⟩

theorem saturated (R : Roster X) (z : X) (n : T.Zero) (d : 53≤T.deg R z) : T.H z := by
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

theorem cap (R : Roster X) (z : X) {p : Place X} (F : Table X)
    (u : F.Zero) (w : F.H z → T.good p) :
    F.deg R z + (T.gap p).toNat ≤ 53 := by
  classical
  have b := subsetBound _ R.L (F.nodup R z u) R.nd (fun a _ => R.full a)
  simp only [List.length_cons,R.size] at b
  unfold gap
  by_cases e : T.good p
  · rw [if_pos e];unfold deg;simp;omega
  · have j : ¬53≤F.deg R z := fun k => e (w (F.saturated R z u k))
    rw [if_neg e];simp;omega

noncomputable def incidences (R : Roster X) (z : X) :=
  T.deg R z + T.turn.deg R z + T.turn.turn.deg R (T.s z)
noncomputable def total (R : Roster X) := (R.L.map (T.incidences R)).sum
noncomputable def credit (z : X) := T.ledger (.w z)

theorem localBound (n : T.Zero) (R : Roster X) (z : X) :
    36*T.incidences R z + T.credit (T.s z) ≤ 36*158 + T.credit z := by
  have a := T.cap R z (p:=.h z) T n (fun h => h)
  have b := T.cap R z (p:=.w z) T.turn n T.fromTurn
  have c := T.cap R (T.s z) (p:=.v z) T.turn.turn n T.fromTwo
  have u := T.budget n (.w z)
  have v := T.budget n (.h z)
  have w := T.budget n (.v z)
  simp only [tick] at u v w
  unfold incidences credit;omega

theorem listBound (n : T.Zero) (R : Roster X) (l : List X) :
    36*(l.map (T.incidences R)).sum + ((l.map T.s).map T.credit).sum ≤
    36*158*l.length+(l.map T.credit).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have q := T.localBound n R a
    simp only [List.map_cons,List.sum_cons,List.length_cons];omega

theorem totalPerm {l k : List X} (f : X → Nat) (p : l.Perm k) :
    (l.map f).sum = (k.map f).sum := by
  induction p with
  | nil => rfl
  | cons a _ h => simp only [List.map_cons,List.sum_cons,h]
  | swap => simp only [List.map_cons,List.sum_cons];omega
  | trans _ _ h k => exact h.trans k

theorem perm (R : Roster X) : R.L.Perm (R.L.map T.s) := by
  apply same _ _ R.nd (mapND _ _ R.nd (fun _ _ _ _ => T.inj))
  intro a;exact ⟨fun _ => List.mem_map.mpr ⟨_,R.full _,T.sj _⟩,fun _ => R.full _⟩

theorem noSwapBound (R : Roster X) (n : T.Zero) : T.total R ≤ 8848 := by
  have p := T.listBound n R R.L
  rw [← totalPerm _ (T.perm R),R.size] at p
  unfold total;omega

theorem force (R : Roster X) (d : 8848 < T.total R) :
    ∃ z, T.s (T.s z)=z := by
  apply Classical.byContradiction;intro h
  exact Nat.not_le_of_lt d (T.noSwapBound R (fun z e => h ⟨z,e⟩))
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

theorem main (R : Table.Roster G.Row) (bound : G.triple.total R > 8848) :
    ∃ r : G.Row, G.CopySet (G.support r) := by
  obtain ⟨r,q⟩ := G.triple.force R bound
  exact ⟨r,_,_,_,_,_,_,_,_,_,_,G.embedding (r:=r) rfl q,rfl⟩

theorem fivePositions (z : G.Row) (a : G.triple.H z) (b : G.triple.V z)
    (c : G.triple.H (G.sigma z)) (d : G.triple.V (G.sigma z))
    (e : G.triple.W (G.back z)) :
    ∃ r : G.Row, G.CopySet (G.support r) := by
  have n : ∃ r, G.sigma (G.sigma r)=r := by
    apply Classical.byContradiction;intro j
    exact G.triple.five (fun r f => j ⟨r,f⟩) z a b c d e
  obtain ⟨r,q⟩ := n
  exact ⟨r,_,_,_,_,_,_,_,_,_,_,G.embedding (r:=r) rfl q,rfl⟩

theorem fiveDegrees (R : Table.Roster G.Row) (z : G.Row)
    (a : 53 ≤ G.triple.deg R z)
    (b : 53 ≤ G.triple.turn.turn.deg R (G.sigma z))
    (c : 53 ≤ G.triple.deg R (G.sigma z))
    (d : 53 ≤ G.triple.turn.turn.deg R (G.sigma (G.sigma z)))
    (e : 53 ≤ G.triple.turn.deg R (G.back z)) :
    ∃ r : G.Row, G.CopySet (G.support r) := by
  by_cases q : G.triple.Zero
  · exact G.fivePositions z (G.triple.saturated R _ q a)
      (G.triple.fromTwo (G.triple.turn.turn.saturated R _ q b))
      (G.triple.saturated R _ q c)
      (G.triple.fromTwo (G.triple.turn.turn.saturated R _ q d))
      (G.triple.fromTurn (G.triple.turn.saturated R _ q e))
  · have n : ∃ r, G.sigma (G.sigma r)=r := by
      apply Classical.byContradiction;intro j
      exact q (fun r f => j ⟨r,f⟩)
    obtain ⟨r,f⟩ := n
    exact ⟨r,_,_,_,_,_,_,_,_,_,_,G.embedding (r:=r) rfl f,rfl⟩
end Flag
end S866

#print axioms S866.Table.inj
#print axioms S866.Table.ji
#print axioms S866.Table.abE
#print axioms S866.Table.acE
#print axioms S866.Table.bcE
#print axioms S866.Table.hf
#print axioms S866.Table.hb
#print axioms S866.Table.vf
#print axioms S866.Table.vb
#print axioms S866.Table.wb
#print axioms S866.Table.seed
#print axioms S866.Table.bridge
#print axioms S866.Table.locate
#print axioms S866.Table.five
#print axioms S866.Table.consecutive
#print axioms S866.Table.separated
#print axioms S866.Table.hturn
#print axioms S866.Table.vturn
#print axioms S866.Table.wturn
#print axioms S866.Table.h2
#print axioms S866.Table.v2
#print axioms S866.Table.w2
#print axioms S866.Table.rotateFour
#print axioms S866.Table.p04578
#print axioms S866.Table.p01234
#print axioms S866.Table.p01567
#print axioms S866.Table.fourTick
#print axioms S866.Table.lap
#print axioms S866.Table.shift
#print axioms S866.Table.transition
#print axioms S866.Table.ring12
#print axioms S866.Table.gapGood
#print axioms S866.Table.hit
#print axioms S866.Table.gap04578
#print axioms S866.Table.gap01234
#print axioms S866.Table.gap01567
#print axioms S866.Table.tadd
#print axioms S866.Table.around
#print axioms S866.Table.modular
#print axioms S866.Table.rotorGap
#print axioms S866.Table.budget
#print axioms S866.Table.fromTurn
#print axioms S866.Table.fromTwo
#print axioms S866.Table.subsetBound
#print axioms S866.Table.same
#print axioms S866.Table.mapND
#print axioms S866.Table.apart
#print axioms S866.Table.neigh
#print axioms S866.Table.nodup
#print axioms S866.Table.saturated
#print axioms S866.Table.cap
#print axioms S866.Table.localBound
#print axioms S866.Table.listBound
#print axioms S866.Table.totalPerm
#print axioms S866.Table.perm
#print axioms S866.Table.noSwapBound
#print axioms S866.Table.force
#print axioms S866.Flag.first
#print axioms S866.Flag.second
#print axioms S866.Flag.apart
#print axioms S866.Flag.diffRow
#print axioms S866.Flag.position
#print axioms S866.Flag.name
#print axioms S866.Flag.outside
#print axioms S866.Flag.rowUnique
#print axioms S866.Flag.nextRow
#print axioms S866.Flag.meetRow
#print axioms S866.Flag.Wcell
#print axioms S866.Flag.Ucell
#print axioms S866.Flag.Wu
#print axioms S866.Flag.Uv
#print axioms S866.Flag.inCol
#print axioms S866.Flag.inRow
#print axioms S866.Flag.sigmaEdge
#print axioms S866.Flag.backEdge
#print axioms S866.Flag.exactEdge
#print axioms S866.Flag.backSigma
#print axioms S866.Flag.sigmaBack
#print axioms S866.Flag.noFix
#print axioms S866.Flag.ends
#print axioms S866.Flag.next
#print axioms S866.Flag.previous
#print axioms S866.Flag.stepUnique
#print axioms S866.Flag.prevUnique
#print axioms S866.Flag.labelUnique
#print axioms S866.Flag.cover
#print axioms S866.Flag.lower
#print axioms S866.Flag.disjoint
#print axioms S866.Flag.level
#print axioms S866.Flag.deep
#print axioms S866.Flag.distinctTen
#print axioms S866.Flag.embedding
#print axioms S866.Flag.main
#print axioms S866.Flag.fivePositions
#print axioms S866.Flag.fiveDegrees
