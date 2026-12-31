import Std

namespace S877
namespace Six
-- Petersen in the form of a centre, three parents and a hexagon.
-- In the 22-point input, index 4+3*j+i is child j of parent 1+i.
def ports (u v : Nat) : Bool :=
  (u == 0 && 1 ≤ v && v ≤ 3) ||
  (1 ≤ u && u ≤ 3 && 4 ≤ v && (v-4)%3 == u-1)

def rim (u v : Nat) : Bool :=
  4 ≤ u && 4 ≤ v && (u-4+1)%6 == v-4

def pet (i j : Fin 10) : Bool :=
  ports i j || ports j i || rim i j || rim j i

def step (u v : Nat) : Bool :=
  4 ≤ u && 4 ≤ v && (u-4+1)%3 == (v-4)%3 &&
    ((u-4)/3+1)%6 == (v-4)/3

def block (i j : Fin 22) : Bool :=
  ports i j || ports j i || step i j || step j i

def atIndex (r : Fin 3) (i : Fin 10) : Fin 22 :=
  if i.val<4 then ⟨i.val, by omega⟩
  else ⟨4+3*((i.val-4+r.val)%6)+(i.val-4)%3, by omega⟩

-- Lifting by residue shifts gives three induced Petersen copies.
theorem edges : ∀ r i j, block (atIndex r i) (atIndex r j) = pet i j := by
  decide +kernel

theorem distinct : ∀ r i s j, atIndex r i = atIndex s j →
    i=j ∧ (4≤i.val → r=s) := by
  intro r i s j h
  have q := congrArg Fin.val h
  unfold atIndex at q
  split at q <;> split at q <;> dsimp only at q <;> omega

theorem diameter : ∀ i j : Fin 10, i≠j → pet i j=false →
    (List.finRange 10).any (fun t => pet i t && pet j t) = true := by decide +kernel

variable {V : Type}
structure Frame (E : V → V → Prop) where
  pt : Fin 22 → V
  inj : ∀ {i j}, pt i=pt j → i=j
  link : ∀ {i j}, block i j=true → E (pt i) (pt j)

def Copy (E : V → V → Prop) (f : Fin 10 → V) :=
  (∀ i j, f i=f j → i=j) ∧ ∀ i j, E (f i) (f j) ↔ pet i j=true

theorem three (E : V → V → Prop)
    (simple : ∀ p, ¬E p p)
    (triangle : ∀ {p q s}, E p s → E q s → ¬ E p q)
    (F : Frame E) :
    ∃ f : Fin 3 → Fin 10 → V, (∀ r, Copy E (f r)) ∧
      (∀ r (i : Fin 10), i.val<4 → f r i=F.pt (atIndex 0 i)) ∧
      (∀ r s (i j : Fin 10), 4≤i.val → f r i=f s j → r=s) := by
  let f := fun r i => F.pt (atIndex r i)
  have push : ∀ r i j, pet i j=true → E (f r i) (f r j) := by
    intro r i j h
    apply F.link
    rw [edges,h]
  refine ⟨f,?_,?_,?_⟩
  · intro r
    constructor
    · intro i j h
      exact (distinct r i r j (F.inj h)).1
    intro i j
    refine ⟨?_,push r i j⟩
    intro e
    have sep : i≠j := by
      intro h
      subst i
      exact simple _ e
    cases h : pet i j with
    | true => rfl
    | false =>
      obtain ⟨t,_,ht⟩ := List.any_eq_true.mp (diameter i j sep h)
      have ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp ht
      exact False.elim (triangle (push r i t a) (push r j t b) e)
  · intro r i h
    simp [f,atIndex,h]
  · intro r s i j hi h
    exact (distinct r i s j (F.inj h)).2 hi

theorem nonopposite : ∀ t : Fin 6, ¬((1=t.val ∨ 1=(t.val+3)%6) ∧
    (5=t.val ∨ 5=(t.val+3)%6)) := by decide +kernel

theorem separate {A B : V → Prop} (R : Fin 6 → V)
    (left : A (R 1) ∧ A (R 5))
    (right : ∃ t : Fin 6, ∀ j, B (R j) → j.val=t.val ∨ j.val=(t.val+3)%6) :
    A≠B := by
  intro h
  subst A
  obtain ⟨t,q⟩ := right
  exact nonopposite t ⟨q 1 left.1,q 5 left.2⟩

theorem multiplicity (W P J : Nat) (records : J=3*W)
    (slots : J≤54*10*P) : W≤180*P := by omega
end Six


namespace Corner

-- (6,j) is the column parent, (i,6) the row parent.
abbrev Pos := Nat × Nat
def axis (k l : Nat) (i j r s : Nat) : Bool :=
  ((i==l-1 && r==0 || i==0 && r==1) && s==(j+1)%k) ||
  (i==1 && r==l-1 && j==(s+3)%k)

def forward (k : Nat) (u v : Pos) : Bool :=
  u.1<k && u.2<k &&
  ((v.1==6 && v.2==u.2) || (v.2==6 && v.1==u.1) ||
   (v.1<k && v.2<k && (axis k k u.1 u.2 v.1 v.2 || axis k k u.2 u.1 v.2 v.1)))

def mandatory (k : Nat) (u v : Pos) : Bool := forward k u v || forward k v u
def obstruction (k j : Nat) : Pos × Pos :=
  if j=0 then ((2,1),(2,6)) else
  if j=1 then ((k-2,k-1),(6,k-1)) else
  if j=2 then ((k-1,k-1),(6,k-1)) else
  if j=k-1 then ((6,k-1),(6,k-1)) else
  if k=5 then ((4,0),(0,1)) else
  if j=3 then ((0,2),(5,1)) else ((5,1),(5,1))

def inspect (k j : Nat) :=
  let s : Pos := (1,j)
  let t : Pos := (2,k-1)
  let (u,v) := obstruction k j
  mandatory k s u && mandatory k t v &&
    (u==v || (s != v && t != u && mandatory k u v))

theorem five : ∀ j : Fin 5, inspect 5 j=true := by decide +kernel
theorem six : ∀ j : Fin 6, inspect 6 j=true := by decide +kernel

-- E is the host adjacency restricted to the indicated coordinates.
structure Local (k : Nat) (E : Pos → Pos → Prop) : Prop where
  gives : ∀ {u v}, mandatory k u v=true → E u v
  tri : ∀ {p q u}, E p u → E q u → ¬E p q
  quad : ∀ {p q u v}, p≠v → q≠u → E p u → E u v → E q v → ¬E p q

theorem blocked {k : Nat} {E : Pos → Pos → Prop} (G : Local k E)
    (size : k=5 ∨ k=6) (j : Nat) (bound : j<k) : ¬E (1,j) (2,k-1) := by
  have h : inspect k j=true := by
    rcases size with h|h
    · subst k; exact five ⟨j,bound⟩
    · subst k; exact six ⟨j,bound⟩
  unfold inspect at h
  cases hq : obstruction k j with
  | mk u v =>
    rw [hq] at h
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at h
    obtain ⟨⟨a,b⟩, e | ⟨⟨p,q⟩,r⟩⟩ := h
    · subst v
      exact G.tri (G.gives a) (G.gives b)
    · exact G.quad p q (G.gives a) (G.gives r) (G.gives b)

theorem escape {k : Nat} {E : Pos → Pos → Prop} (G : Local k E)
    (size : k=5 ∨ k=6) (j : Nat) (matchEdge : E (1,j) (2,k-1)) : k≤j := by
  by_cases t : j<k
  · exact False.elim (blocked G size j t matchEdge)
  · omega

-- The lap sends target row 2 to 0. A return to 2 would
-- require the forbidden edge across the two negative columns.
theorem long {k : Nat} {E : Pos → Pos → Prop} (G : Local k E)
    (size : k=5 ∨ k=6) (T : Nat → Nat) (first : T 2=0)
    (next : E (1,k-2) (T 0,k-1)) : T 2≠2 ∧ T (T 2)≠2 := by
  rw [first]
  constructor
  · decide
  · intro e
    rw [e] at next
    exact blocked G size (k-2) (by omega) next

-- The horizontal sibling gives row l-1, column k-4.
-- The vertical sibling gives row 4 mod l, column 1.
theorem mixed (E : Pos → Pos → Prop)
    (h : E (1,4) (5,1)) (v : E (1,4) (4,1))
    (uniq : ∀ i j a b c, E (i,j) (a,c) → E (i,j) (b,c) → a=b) :
    False := (by decide : (5:Nat)≠4) (uniq 1 4 5 4 1 h v)

theorem side (k arcs : Nat) (cyclePlus : k+2≤arcs) : 2*k+4≤2*arcs := by omega

theorem lower (k w s0 sp sm tp tm mid extra : Nat)
    (_size : k=5 ∨ k=6) (centre : s0=2*k)
    (neighbours : 2*k+4≤sp ∧ 2*k+4≤sm)
    (second : 8≤tp ∧ 8≤tm) (middle : k=6 → 6≤mid)
    (newLine : 6≤extra)
    (account : s0+sp+sm+tp+tm+mid+extra≤2*w) :
    (k=5 → 30≤w) ∧ (k=6 → 36≤w) := by omega

theorem wide (d a b t : Nat) (base : 5≤d)
    (_two : a≥4 ∧ b≥4) (sides : a+b+t≥2*d) : 10≤a+b+t := by omega
end Corner

namespace Outside
-- Both escaping columns coincide at X. With only eight darts,
-- X has exactly four rows and two opposite shifts. Code the rows
-- 1,2,-2,-1 as 0,1,2,3. The X to -1 shift sends 0 to 1 and
-- 2 to 3. It cannot send 3 to 0 by the saturated sibling match.
theorem four (p : Fin 4 → Fin 4) (inj : ∀ i j, p i=p j → i=j)
    (fwd : p 0=1) (rev : p 2=3)
    (noPair : p 1≠0) (noLoop : p 1≠1) (sealed : p 3≠0) : False := by
  have h : p 1≠3 := fun e => (by decide : (1:Fin 4)≠2) (inj 1 2 (e.trans rev.symm))
  have m : p 1=2 := by omega
  have a : p 3≠1 := fun e => (by decide : (3:Fin 4)≠0) (inj 3 0 (e.trans fwd.symm))
  have b : p 3≠2 := fun e => (by decide : (3:Fin 4)≠1) (inj 3 1 (e.trans m.symm))
  have c : p 3≠3 := fun e => (by decide : (3:Fin 4)≠2) (inj 3 2 (e.trans rev.symm))
  omega

theorem spill (s : Nat) (even : 2∣s) (cases : 12≤s ∨ (8≤s ∧ s≠8)) :
    10≤s := by omega

theorem sharpen (k w extra : Nat)
    (spillCost : 10≤extra)
    (budget : 2*k+2*(2*k+4)+2*8+6*(k-5)+extra≤2*w) :
    (k=5 → 32≤w) ∧ (k=6 → 38≤w) := by omega

-- The two crossing cells reached by the pair are distinct.
theorem corners (k : Nat) (size : k=5 ∨ k=6) :
    (1,k-1)≠(k-1,1) := by
  intro h
  have e := congrArg Prod.fst h
  simp only at e
  omega
end Outside

namespace Five
open Corner

-- On each of 1→2, 2→3, 3→4 we have 4→0→1.
-- Closing immediately would clash with the sibling in column 4.
theorem fourth (E : Pos → Pos → Prop)
    (unique : ∀ i j a b c, E (i,j) (a,c) → E (i,j) (b,c) → a=b)
    (i : Nat) (_range : 1≤i ∧ i≤3)
    (sibling : E (i,1) ((i+2)%5,4)) : ¬E (i,1) (i+1,4) := by
  intro h
  have e := unique _ _ _ _ _ sibling h
  omega

-- An incoming edge u→v contributes the arc v→u in the middle row.
-- With two links, the reverse has to come from the outgoing link.
theorem propagate (p q : Nat → Nat → Prop)
    (noOppP : ∀ i j, p i j → ¬p j i)
    (noOppQ : ∀ i j, q i j → ¬q j i)
    (balance : ∀ i j, (p j i ∨ q i j) → (p i j ∨ q j i)) :
    p=q := by
  funext i j
  apply propext
  constructor
  · intro h
    exact (balance j i (.inl h)).resolve_left (noOppP i j h)
  · intro h
    exact (balance i j (.inr h)).resolve_right (noOppQ i j h)

-- The four-cycle 4→0→1→t→4 cannot propagate twice.
theorem triangle (E : Pos → Pos → Prop)
    (tri : ∀ {u v w}, E u v → E v w → ¬E u w)
    (forced : E (1,1) (3,4))
    (p q : Nat → Nat → Prop) (same : p=q)
    (inEdge : ∀ i j, p i j → E (1,i) (2,j))
    (outEdge : ∀ i j, q i j → E (2,i) (3,j))
    (t : Nat) (start : p 1 t) (finish : p t 4) : False := by
  subst q
  exact tri (inEdge _ _ start) (outEdge _ _ finish) forced

-- In a propagated five-cycle 4→0→1→Y→X→4 the two
-- named external positions are different. Each adds degree ≥2.
theorem twoFresh (p q r : Nat → Nat → Prop) (s : p=q) (t : q=r)
    (X Y : Nat) (loopless : ∀ i, ¬p i i)
    (last : p X 4) (middle : p Y X) (first : p 1 Y)
    (left : ∀ i, p i 4 → 5≤i) (right : ∀ j, r 1 j → 5≤j) :
    5≤X ∧ 5≤Y ∧ X≠Y := by
  subst q
  subst r
  refine ⟨left _ last,right _ first,?_⟩
  intro h
  subst Y
  exact loopless X middle

theorem twoCost (extra a b common : Nat)
    (degA : 2≤a) (degB : 2≤b) (simple : common≤1)
    (count : a+b≤extra+common) : 16≤2*(5+extra) := by omega

-- The two inner rows have a common link of length m.
-- a is the outer-to-inner length on this side, z the link to
-- the opposite outer row, e the total to external rows.
def link (n : Nat) : Prop := n=0 ∨ 3≤n

theorem inner (a m z e d : Nat) (la : a≥4) (lm : m≥4)
    (lz : link z) (le : link e) (total : d=a+m+z+e)
    (ev : 2∣d) (propagateTwo : z+e=0 → a=m ∧ a≠4) :
    10≤d ∧ (d=10 → a=5 ∧ m=5 ∧ z=0 ∧ e=0) ∧
    (d=12 → m=5 → a=4 ∧ z+e=3) := by
  unfold link at *
  by_cases h : z+e=0
  · have r := propagateTwo h
    omega
  · omega

-- Left inner total ten, right twelve. Residuals of the two
-- outer rows and the right inner row are 4,5,3 respectively.
theorem unpaired (x y f g h : Nat) (lx : link x) (ly : link y)
    (lf : link f) (lg : link g) (lh : link h)
    (a : x+y+f=4) (b : x+g=5) (c : y+h=3) : 12≤f+g+h := by
  unfold link at *
  omega

structure Half (m : Nat) where
  a : Nat
  z : Nat
  e : Nat
  f : Nat
  d : Nat
  s : Nat
  la : a≥4
  lz : link z
  le : link e
  lf : link f
  total : d=a+m+z+e
  ev : 2∣d
  same : z+e=0 → a=m ∧ a≠4
  outer : 14≤s
  outerEven : 2∣s

theorem oneTight {m : Nat} (A B : Half m) (x extra : Nat)
    (lm : 4≤m) (lx : link x)
    (oa : A.s=5+A.a+x+B.z+A.f) (ob : B.s=5+B.a+x+A.z+B.f)
    (outside : A.f+B.f+A.e+B.e≤extra) (spill : 10≤extra)
    (both : A.d=10 → B.d=10 → 32≤A.s+B.s)
    (tight : A.d=10) : 62≤A.d+B.d+A.s+B.s+extra := by
  have ra := inner _ _ _ _ _ A.la lm A.lz A.le A.total A.ev A.same
  have rb := inner _ _ _ _ _ B.la lm B.lz B.le B.total B.ev B.same
  have ha := ra.2.1 tight
  have sa := A.outer
  have sb := B.outer
  have ev := B.ev
  have va := A.outerEven
  have vb := B.outerEven
  by_cases h : B.d=10
  · have := both tight h
    omega
  by_cases k : B.d=12 ∧ A.s=14 ∧ B.s=14
  · have hb := rb.2.2 k.1 ha.2.1
    have := unpaired x B.z A.f B.f B.e lx B.lz A.lf B.lf B.le
      (by omega) (by omega) hb.2
    omega
  omega

theorem receiver (m x extra w : Nat) (A B : Half m)
    (lm : 4≤m) (lx : link x)
    (oa : A.s=5+A.a+x+B.z+A.f) (ob : B.s=5+B.a+x+A.z+B.f)
    (outside : A.f+B.f+A.e+B.e≤extra) (spill : 10≤extra)
    (both : A.d=10 → B.d=10 → 32≤A.s+B.s)
    (budget : 10+A.d+B.d+A.s+B.s+extra≤2*w) : 36≤w := by
  by_cases a : A.d=10
  · have := oneTight A B x extra lm lx oa ob outside spill both a
    omega
  by_cases b : B.d=10
  · have := oneTight B A x extra lm lx ob oa (by omega) spill
      (fun u v => by have := both v u; omega) b
    omega
  have r := inner _ _ _ _ _ A.la lm A.lz A.le A.total A.ev A.same
  have s := inner _ _ _ _ _ B.la lm B.lz B.le B.total B.ev B.same
  have ea := A.ev
  have eb := B.ev
  have sa := A.outer
  have sb := B.outer
  omega

theorem oldSix (w q : Nat) (heavy : 38≤w) (rule : 36≤w → q=34) :
    2*100+2*70+q=374 ∧ 2*100+2*70+q<394 := by
  have := rule (by omega)
  omega
end Five

namespace Price
-- Scores are integers. A short neighbour
-- of weight twelve discounts a full position of a five or six.
def clear5 (a b c d e : Bool) :=
  !(a && b || b && c || c && d || d && e || e && a)
def clear6 (a b c d e f : Bool) :=
  !(a && b || b && c || c && d || d && e || e && f || f && a)
theorem independent5 : ∀ a b c d e : Bool, clear5 a b c d e=true →
    [a,b,c,d,e].count true ≤ 2 := by decide +kernel
theorem independent6 : ∀ a b c d e f : Bool, clear6 a b c d e f=true →
    [a,b,c,d,e,f].count true ≤ 3 := by decide +kernel

theorem small (u v : Nat) (a : u≤2) (b : v≤3) :
    2400≤6*(65*u+90*(5-u)) ∧ 2400≤6*(58*v+76*(6-v)) := by omega

theorem fixed :
    2400≤24*100 ∧ 2400≤40*60 ∧ 2400≤16*70+24*54 ∧
    2400≤42*58 ∧ 2400≤48*50 ∧ 2400≤60*40 ∧ 2400≤72*34 := by decide

theorem splitCases (w p : Nat)
    (cases : w=22 ∧ 13≤p ∨ w=23 ∧ 7≤p) :
    2400≤2*w*54+2*p := by omega

-- At one end each contributing fifteen consumes ten darts,
-- at most four of which are also next to a short twelve.
structure Slot where
  left : Bool
  right : Bool
  exclusive : left=true → right=false
def count (s : Slot) := [s.left,s.right].count true

theorem one (s : Slot) : count s≤1 := by
  obtain ⟨a,b,h⟩ := s
  cases a <;> cases b <;> simp [count] at *
  contradiction

theorem capacity (L : List Slot) : (L.map count).sum≤L.length := by
  induction L with
  | nil => simp
  | cons h t ih =>
    have m := one h
    simp only [List.map_cons,List.length_cons,List.sum_cons]
    omega

theorem endMarks (L : List Slot) (u marks : Nat)
    (radius : L.length≤29) (sources : (L.map count).sum=10*u)
    (limit : marks≤4*u) : marks≤8 := by
  have z := capacity L
  omega

theorem singleReceiver (w m n q : Nat) (weight : 25≤w)
    (mark : m≤8 ∧ n≤8) (cost : q+6*(m+n)=100*w) :
    2400≤q := by omega

theorem largerReceiver (w m q : Nat) (weight : 26≤w)
    (cap : m≤2*w) (small : w≤29 → m≤16)
    (cost : q+7*m=100*w) : 2400≤q := by omega

theorem atMostFour (n d e : Nat)
    (large : 5≤n) (degree : d<n ∧ d+2*(n-1)≤2*e) (budget : 3*e≤23) :
    d≤4 := by omega

-- In the two-twelve case the two wings are the two edges meeting
-- the short ends. A wing of weight 21 forces a heavy receiver.
inductive Wing where
  | five | six | seven | other
  deriving DecidableEq, BEq
def value : Wing → Nat
  | .five => 65
  | .six => 58
  | .seven => 58
  | .other => 55
def maximum (u v : Wing) : Nat :=
  if u == .five && v == .five then 34
  else if (u == .five && v == .six) || (u == .six && v == .five) then 0
  else if (u == .five && v == .seven) || (u == .seven && v == .five) then 43
  else if u == .five || v == .five then 44
  else if u == .six || v == .six || u == .seven || v == .seven then 50
  else 55

theorem both (u v : Wing) (r : Nat) (bound : r≤maximum u v) :
    200+value u+value v+r≤366 := by
  have h : 200+value u+value v+maximum u v≤366 := by
    cases u <;> cases v <;> decide
  omega

-- At most one twelve. Count lights and sum heavy charges
-- separately after applying the two endpoint rules.
theorem noTwelve (l s t : Nat) (limit : l≤3) (light : s≤90*l)
    (heavy : (l=0 → t≤5*70) ∧ (l=1 → t≤2*70+2*58) ∧
    (l=2 → t≤70+2*58) ∧ (l=3 → t≤50+34)) :
    s+t≤366 := by
  obtain ⟨a,b,c,d⟩ := heavy
  omega

theorem oneTwelve (l s t : Nat) (limit : l≤2)
    (zero : l=0 → s=0 ∧ t≤2*70+2*58)
    (oneExtra : l=1 → (s≤65 ∧ t≤70+2*58) ∨ (s≤90 ∧ t≤50+2*60))
    (twoExtra : l=2 → s≤65+90 ∧ t≤2*50) :
    100+s+t≤366 := by omega

theorem miss : ∀ a b c d e : Bool, clear5 a b c d e=true →
    34*5+6*[a,b,c,d,e].count true ≤ 182 := by decide +kernel
end Price

namespace Width
-- Five named cells in a row or column. The old three names
-- and both new names are distinct by the two meeting tests.
theorem fiveNames {V : Type} (a b c d e : V) [DecidableEq V]
    (old : a≠b ∧ a≠c ∧ b≠c)
    (fresh : d≠a ∧ d≠b ∧ d≠c ∧ e≠a ∧ e≠b ∧ e≠c ∧ e≠d) :
    [e,d,a,b,c].Nodup := by
  simp [List.nodup_cons,old.1,old.2.1,old.2.2,fresh.1,fresh.2.1,
    fresh.2.2.1,fresh.2.2.2.1,fresh.2.2.2.2.1,fresh.2.2.2.2.2.1,fresh.2.2.2.2.2.2]

theorem receiver (r c w : Nat) (a : 5≤r) (b : 5≤c)
    (small : w≤21 → r≤4 ∨ c≤4) : 22≤w := by omega

theorem seven (w u v : Nat) (normal : u=2*7 ∧ v=2*7)
    (separate : u+v≤w) : 28≤w := by omega

theorem noOther (a b c : Nat) (far : 22≤a) (near : b≠12 ∧ c≠12) :
    a≠12 ∧ b≠12 ∧ c≠12 := by omega
end Width

namespace Global

-- All scores integral. General and hit-sensitive estimates
-- are proved simultaneously on the same records.
structure Record where
  f : Nat
  b : Nat
  l : Nat
  q : Nat
  hit : Nat
  split : f+b+l=55
  even : 2∣b
  long : l=0 ∨ 3≤l
  main : q≤366*b+270*l
  five : l=5 → q≤366*b+250*l
  miss : f=0 → l=3 → hit=0 → q≤366*b+182*l

theorem pentagon (x : Record) : x.q+78*x.f≤19842 ∧
    x.q≤19578+186*x.f+264*x.hit := by
  have a := x.split
  have b := x.even
  have c := x.long
  have d := x.main
  by_cases g : x.f=0
  · by_cases h : x.l=5
    · have z := x.five h
      omega
    by_cases t : x.l=3 ∧ x.hit=0
    · have z := x.miss g t.1 t.2
      omega
    · omega
  · omega

theorem sumPent (L : List Record) :
    (L.map Record.q).sum+78*(L.map Record.f).sum≤19842*L.length ∧
    (L.map Record.q).sum≤19578*L.length+186*(L.map Record.f).sum+
    264*(L.map Record.hit).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    have p := pentagon h
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem sumOpen (L : List Nat) (floor : ∀ q∈L, 2400≤q) :
    2400*L.length≤L.sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    have a := floor h (by simp)
    have b := ih (fun q e => floor q (by simp [e]))
    simp only [List.length_cons,List.sum_cons]
    omega

theorem ledger (L : List Record) (E : List Nat) (I P M : Nat)
    (count : L.length=58094400) (openCost : ∀ q∈E, 2400≤q)
    (tot : E.sum=(L.map Record.q).sum) (inc : I=E.length+15*P)
    (fixed : (L.map Record.f).sum=12*P) (hits : (L.map Record.hit).sum=M) :
    2400*I≤1152709084800+35064*P ∧
    2400*I≤1137372163200+38232*P+264*M := by
  have h := sumPent L
  have l := sumOpen E openCost
  omega

theorem thresholds (I P M : Nat)
    (a : 2400*I≤1152709084800+35064*P)
    (b : 2400*I≤1137372163200+38232*P+264*M) :
    (480295453≤I → 0<P) ∧ (P=0 → I≤480295452) ∧
    (P=0 → M=0 → I≤473905068) ∧ (P=0 → 480000000≤I → 55408473≤M) := by omega
end Global

end S877

#print axioms S877.Six.edges
#print axioms S877.Six.distinct
#print axioms S877.Six.diameter
#print axioms S877.Six.three
#print axioms S877.Six.nonopposite
#print axioms S877.Six.separate
#print axioms S877.Six.multiplicity
#print axioms S877.Corner.five
#print axioms S877.Corner.six
#print axioms S877.Corner.blocked
#print axioms S877.Corner.escape
#print axioms S877.Corner.long
#print axioms S877.Corner.mixed
#print axioms S877.Corner.side
#print axioms S877.Corner.lower
#print axioms S877.Corner.wide
#print axioms S877.Outside.four
#print axioms S877.Outside.spill
#print axioms S877.Outside.sharpen
#print axioms S877.Outside.corners
#print axioms S877.Five.fourth
#print axioms S877.Five.propagate
#print axioms S877.Five.triangle
#print axioms S877.Five.twoFresh
#print axioms S877.Five.twoCost
#print axioms S877.Five.inner
#print axioms S877.Five.unpaired
#print axioms S877.Five.oneTight
#print axioms S877.Five.receiver
#print axioms S877.Five.oldSix
#print axioms S877.Price.independent5
#print axioms S877.Price.independent6
#print axioms S877.Price.small
#print axioms S877.Price.fixed
#print axioms S877.Price.splitCases
#print axioms S877.Price.one
#print axioms S877.Price.capacity
#print axioms S877.Price.endMarks
#print axioms S877.Price.singleReceiver
#print axioms S877.Price.largerReceiver
#print axioms S877.Price.atMostFour
#print axioms S877.Price.both
#print axioms S877.Price.noTwelve
#print axioms S877.Price.oneTwelve
#print axioms S877.Price.miss
#print axioms S877.Width.fiveNames
#print axioms S877.Width.receiver
#print axioms S877.Width.seven
#print axioms S877.Width.noOther
#print axioms S877.Global.pentagon
#print axioms S877.Global.sumPent
#print axioms S877.Global.sumOpen
#print axioms S877.Global.ledger
#print axioms S877.Global.thresholds
