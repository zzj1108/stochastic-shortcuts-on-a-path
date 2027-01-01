import Std
set_option maxHeartbeats 600000

namespace S880
namespace Frame

-- Indices for the six core vertices, the three tips and the
-- three distinct insertions of the open state, in that order.
abbrev Six := Fin 6
abbrev Base := Fin 12
def core (i : Six) : Base := ⟨i.val, by omega⟩
def meet (i : Six) : Base := ⟨9+i.val%3, by omega⟩
def target (i : Six) (s : Bool) : Six := if s then i+2 else i+4
def forward (i j : Nat) : Bool :=
  (decide (i<6) && (j==(i+1)%6 || j==6+i%3)) ||
  (decide (6≤i ∧ i<9 ∧ 9≤j) && !(i%3==j%3))
def near (x y : Base) : Bool := forward x.val y.val || forward y.val x.val

theorem disjoint : ∀ (i : Six) (z : Base),
    (near (core i) z && near (meet i) z) = false := by decide

def via (i : Six) (j : Base) : Base :=
  if j.val < 6 then
    if j.val=(i.val+3)%6 then ⟨6+i.val%3,by omega⟩
    else if j.val=(i.val+2)%6 then core (i+1) else core (i+5)
  else ⟨6+(6-(j.val%3+i.val%3))%3,by omega⟩

theorem blocked : ∀ (i : Six) (j : Base),
    j = core i ∨ j = meet i ∨ near (core i) j=true ∨ near (meet i) j=true ∨
    (near (core i) (via i j)=true ∧ near j (via i j)=true) ∨
    (near (meet i) (via i j)=true ∧ near j (via i j)=true) := by decide

theorem twoTargets : ∀ i : Six,
    target i true ≠ target i false ∧ target i true ≠ i ∧ target i false ≠ i ∧
    near (core (target i true)) (core (i+3))=true ∧
    near (core (target i false)) (core (i+3))=true ∧ i+3≠i := by decide

theorem possibleChord : ∀ i j : Six, i≠j → meet i ≠ meet j →
    near (core i) (core j)=false → ∃ s, j=target i s := by decide

-- A simple host of girth at least five. Only existence of the
-- explicitly chosen meetings, not arbitrary pairs, is needed.
structure Chart (V : Type) where
  E : V → V → Prop
  rev : ∀ {x y}, E x y → E y x
  loop : ∀ {x}, ¬ E x x
  tri : ∀ {x y z}, E x y → E y z → ¬E x z
  unique : ∀ {x y u v}, x≠y → E x u → E y u → E x v → E y v → u=v
  h : Base → V
  inj : ∀ {i j}, h i=h j → i=j
  frame : ∀ i j, E (h i) (h j) ↔ near i j=true
  p : Six → V
  left : ∀ i, E (h (core i)) (p i)
  right : ∀ i, E (h (meet i)) (p i)
  t : Six → Bool → V
  low : ∀ i s, E (p i) (t i s)
  high : ∀ i s, E (h (core (target i s))) (t i s)

variable {V : Type} (G : Chart V)

theorem fresh (i : Six) (z : Base) : G.p i ≠ G.h z := by
  intro e
  have a := G.left i
  have b := G.right i
  rw [e,G.frame] at a b
  have k := disjoint i z
  simp [a,b] at k

theorem noShared (i : Six) (a b k : Base) (h : a≠b)
    (pa : G.E (G.h a) (G.p i)) (pb : G.E (G.h b) (G.p i))
    (x : near a k=true) (y : near b k=true) : False := by
  exact fresh G i k (G.unique (fun eq => h (G.inj eq)) pa pb
    ((G.frame _ _).2 x) ((G.frame _ _).2 y))

theorem only (i : Six) (j : Base) (e : G.E (G.h j) (G.p i)) :
    j=core i ∨ j=meet i := by
  by_cases a : j=core i
  · exact .inl a
  by_cases b : j=meet i
  · exact .inr b
  rcases blocked i j with c|c|c|c|⟨x,y⟩|⟨x,y⟩
  · exact False.elim (a c)
  · exact False.elim (b c)
  · exact False.elim (G.tri ((G.frame _ _).2 c) e (G.left i))
  · exact False.elim (G.tri ((G.frame _ _).2 c) e (G.right i))
  · exact False.elim (noShared G i _ j (via i j) (Ne.symm a) (G.left i) e x y)
  · exact False.elim (noShared G i _ j (via i j) (Ne.symm b) (G.right i) e x y)

theorem atCore (i j : Six) (e : G.E (G.h (core j)) (G.p i)) : j=i := by
  have h := only G _ _ e
  rcases h with a|a
  · exact Fin.ext (congrArg (fun t : Base => t.val) a)
  · have k := congrArg (fun t : Base => t.val) a
    simp [core,meet] at k
    omega

theorem distinct (i j : Six) (h : G.p i=G.p j) : i=j := by
  apply atCore G j i
  rw [← h]
  exact G.left i

theorem chord (i j : Six) (a : G.E (G.p i) (G.p j)) : ∃ s, j=target i s := by
  apply possibleChord
  · intro e; subst j; exact G.loop a
  · intro e
    have h := G.right i
    rw [e] at h
    exact G.tri h a (G.right j)
  · cases c : near (core i) (core j) with
    | false => rfl
    | true =>
      have b := (G.frame _ _).2 c
      have k := G.unique (fresh G i (core j)) (G.rev (G.left i)) (G.rev b)
        a (G.left j)
      exact False.elim (fresh G j _ k.symm)

theorem forced (i j : Six) (a : G.E (G.p i) (G.p j)) :
    ∃ s, G.t i s=G.p j := by
  obtain ⟨s,rfl⟩ := chord G i j a
  exact ⟨s,G.unique (fresh G _ _) (G.low i s) (G.high i s) a (G.left _)⟩

theorem newHead (i : Six) (s : Bool) (z : Base) : G.t i s≠G.h z := by
  intro h
  have e := G.rev (G.low i s)
  have f := G.high i s
  rw [h] at e f
  have r := only G _ _ e
  rw [G.frame] at f
  have test : ∀ (a : Six) (b : Bool),
      near (core (target a b)) (core a)=false ∧
      near (core (target a b)) (meet a)=false := by decide
  rcases r with rfl|rfl
  · simp [(test i s).1] at f
  · simp [(test i s).2] at f

theorem differentHeads (i : Six) : G.t i true ≠ G.t i false := by
  obtain ⟨a,_,_,b,c,_⟩ := twoTargets i
  intro e
  have u := G.high i true
  rw [e] at u
  have ne : G.h (core (target i true))≠G.h (core (target i false)) := by
    intro eq
    exact a (Fin.ext (congrArg (fun t : Base => t.val) (G.inj eq)))
  exact newHead G _ _ _ (G.unique ne u (G.high i false)
    ((G.frame _ _).2 b) ((G.frame _ _).2 c))

-- Two witnesses with a prescribed initial and terminal point agree.
theorem oneWay (i j : Six) (s r : Bool)
    (a : G.p i=G.p j) (b : G.t i s=G.t j r) : (i,s)=(j,r) := by
  have d := distinct G i j a
  subst j
  cases s <;> cases r
  · rfl
  · exact False.elim (differentHeads G i b.symm)
  · exact False.elim (differentHeads G i b)
  · rfl

def witness (x y : V) (z : Six × Bool) :=
  (G.p z.1=x ∧ G.t z.1 z.2=y) ∨ (G.p z.1=y ∧ G.t z.1 z.2=x)

theorem atMostTwo (x y : V) (a b c : Six × Bool) (u : witness G x y a)
    (v : witness G x y b) (w : witness G x y c) : a=b ∨ a=c ∨ b=c := by
  rcases u with ⟨i,j⟩|⟨i,j⟩ <;> rcases v with ⟨k,l⟩|⟨k,l⟩
  · exact .inl (oneWay G _ _ _ _ (i.trans k.symm) (j.trans l.symm))
  · rcases w with ⟨m,n⟩|⟨m,n⟩
    · exact .inr (.inl (oneWay G _ _ _ _ (i.trans m.symm) (j.trans n.symm)))
    · exact .inr (.inr (oneWay G _ _ _ _ (k.trans m.symm) (l.trans n.symm)))
  · rcases w with ⟨m,n⟩|⟨m,n⟩
    · exact .inr (.inr (oneWay G _ _ _ _ (k.trans m.symm) (l.trans n.symm)))
    · exact .inr (.inl (oneWay G _ _ _ _ (i.trans m.symm) (j.trans n.symm)))
  · exact .inl (oneWay G _ _ _ _ (i.trans k.symm) (j.trans l.symm))

end Frame

namespace Load

-- A short list of oriented witnesses in one open chart.
theorem two {V : Type} (G : Frame.Chart V) (x y : V)
    (ls : List (Frame.Six × Bool)) (nd : ls.Nodup)
    (hits : ∀ a ∈ ls, Frame.witness G x y a) : ls.length≤2 := by
  match ls with
  | [] | [_] | [_,_] => simp
  | a::b::c::rs =>
    have h := Frame.atMostTwo G x y a b c (hits _ (by simp))
      (hits _ (by simp)) (hits _ (by simp))
    simp at nd
    rcases h with h|h|h
    · exact False.elim (nd.1.1 h)
    · exact False.elim (nd.1.2.1 h)
    · exact False.elim (nd.2.1.1 h)

-- Each near frame edge touches h. A third-step spoke touches
-- neither endpoint in h. The list is for one fixed undirected edge.
theorem packed {V : Type} (G : Frame.Chart V) (x y : V)
    (ls : List (Frame.Six × Bool)) (nd : ls.Nodup)
    (hits : ∀ a ∈ ls, Frame.witness G x y a)
    (old : Nat) (once : old≤1)
    (touch : old=1 → ∃ i, x=G.h i ∨ y=G.h i) :
    2*old+ls.length≤2 := by
  have t := two G x y ls nd hits
  by_cases z : old=0
  · omega
  obtain ⟨i,h⟩ := touch (by omega)
  cases ls with
  | nil => simp; omega
  | cons a rs =>
    have u := Frame.fresh G a.1 i
    have v := Frame.newHead G a.1 a.2 i
    rcases hits a (by simp) with ⟨p,q⟩|⟨p,q⟩ <;>
      rcases h with h|h <;> first | exact False.elim (u (p.trans h)) |
        exact False.elim (v (q.trans h))

structure Row where
  c : Nat
  t : Nat
  z : Nat
  l : Nat
  b : Nat
  neighborC : Nat
  neighborT : Nat
  coreCount : neighborC=c+2*t
  tipCount : neighborT=2*c+z
  pack : 2*(c+t+z+l)+b≤2

def total (f : Row → Nat) (rs : List Row) := (rs.map f).sum

theorem sumLocal (rs : List Row) :
    total Row.neighborC rs=total Row.c rs+2*total Row.t rs ∧
    total Row.neighborT rs=2*total Row.c rs+total Row.z rs ∧
    2*(total Row.c rs+total Row.t rs+total Row.z rs+total Row.l rs)+
      total Row.b rs≤2*rs.length := by
  induction rs with
  | nil => decide
  | cons a rs ih =>
    have i := a.coreCount
    have j := a.tipCount
    have k := a.pack
    simp only [total,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

-- First choose any incoming flip except the return. For the next
-- step exactly one incoming flip selects the marked tip as the new one.
-- The two last-step totals below use that path count.
theorem edge (rs : List Row) (w : Nat)
    (core : total Row.c rs=2*w)
    (degC : total Row.neighborC rs=3*total Row.c rs)
    (degT : total Row.neighborT rs=3*total Row.t rs)
    (second : total Row.l rs=2*total Row.z rs)
    (third : total Row.b rs=2*total Row.z rs) : 12*w≤rs.length := by
  have h := sumLocal rs
  omega

theorem vertex (S N c t z l : Nat)
    (deg : 2*c=2*S) (leg : 2*t=c) (insert : z=t)
    (second : l=2*z) (distinct : c+t+z+l≤N) : 3*S≤N := by omega

theorem omittedBoth (Sx Sy N ux uy : Nat) (x : ux=3*Sx) (y : uy=3*Sy)
    (apart : ux+uy≤N) : 3*(Sx+Sy)≤N := by omega

-- Aggregate edge and vertex loads on the open part of the complement.
-- D=86240 and 57D=4915680.
theorem edgeDeficit (delta w P p comp : Nat) (inside : p≤P)
    (loads : w+2*p+comp=86240) (size : 12*comp+10*P≤delta) :
    1034880+10*P≤delta+12*w+24*p ∧ 1034880≤delta+12*w+14*P := by omega

theorem vertexDeficit (delta S P p comp : Nat) (inside : p≤P)
    (loads : S+6*p+comp=4915680) (size : 3*comp+10*P≤delta) :
    14747040+10*P≤delta+3*S+18*p ∧ 14747040≤delta+3*S+8*P := by omega

theorem oneMissing (N delta P : Nat) (mass : N+delta=2662660000)
    (bound : 1034880≤delta+14*P) : N≤2661625120+14*P := by omega

theorem oneVertex (N delta P : Nat) (mass : N+delta=2662660000)
    (bound : 14747040≤delta+8*P) : N≤2647912960+8*P := by omega

-- At an endpoint with d supported edges at most (d-1)(d-2)/2
-- branch pairs are available per edge, each of mass at most 56.
theorem star (d S delta P : Nat) (cap : S≤28*(d*(d-1)*(d-2)))
    (bound : 14747040≤delta+3*S+8*P) :
    14747040≤delta+84*(d*(d-1)*(d-2))+8*P := by omega

theorem giant (delta P w S : Nat)
    (edgeGap : 1034880≤delta+12*w+14*P)
    (vertexGap : 14747040≤delta+3*S+8*P)
    (none : P=0) (small : delta≤1000000) :
    2907≤w ∧ 4582347≤S := by omega

end Load
namespace Three

-- A common Petersen copy through a PAIR is counted in the
-- cap l. At a triple each copy has a three-bit membership vector.
theorem bits (x y z : Nat) (a : x≤1) (b : y≤1) (c : z≤1) :
    x+y+z≤1+x*y+x*z+y*z ∧
    2*(x+y+z)≤3+x*y+x*z+y*z := by
  rcases (show x=0 ∨ x=1 by omega) with rfl|rfl <;>
    rcases (show y=0 ∨ y=1 by omega) with rfl|rfl <;>
    rcases (show z=0 ∨ z=1 by omega) with rfl|rfl <;> decide

structure Mark where
  x : Nat
  y : Nat
  z : Nat
  one : x≤1 ∧ y≤1 ∧ z≤1

def singles (ms : List Mark) := (ms.map fun m => m.x+m.y+m.z).sum
def overlaps (ms : List Mark) :=
  (ms.map fun m => m.x*m.y+m.x*m.z+m.y*m.z).sum

theorem joint (ms : List Mark) : 4*singles ms≤5*ms.length+3*overlaps ms := by
  induction ms with
  | nil => decide
  | cons m ms ih =>
    have := bits m.x m.y m.z m.one.1 m.one.2.1 m.one.2.2
    simp only [singles,overlaps,List.length_cons,List.map_cons,List.sum_cons] at *
    omega

theorem allThree (ms : List Mark) (delta x y z : Nat)
    (cost : 3*1034880+30*ms.length≤3*delta+12*(x+y+z)+24*singles ms) :
    1034880≤delta+4*(x+y+z)+6*overlaps ms := by
  have := joint ms
  omega

theorem exceptions (ms : List Mark) (delta x y z : Nat)
    (budget : delta≤1000000) (cap : overlaps ms≤3*1540)
    (cost : 3*1034880+30*ms.length≤3*delta+12*(x+y+z)+24*singles ms) :
    1790≤x+y+z ∧ (597≤x ∨ 597≤y ∨ 597≤z) := by
  have := allThree ms delta x y z cost
  omega

theorem single (P p delta : Nat) (budget : delta≤1000000) (inside : p≤P)
    (cost : 1034880+10*P≤delta+24*p) : 2492≤p ∧ 2492≤P := by omega

theorem pair (P p q delta l : Nat) (budget : delta≤1000000)
    (cap : p+q≤P+l)
    (left : 1034880+10*P≤delta+24*p)
    (right : 1034880+10*P≤delta+24*q) :
    17440≤P+6*l ∧ (l≤1540 → 8200≤P) ∧
    (l≤55 → 17110≤P) ∧ (l≤1 → 17434≤P) := by omega

-- Every one of the 57 incident edges has exactly two other
-- incident companions at the vertex in a Petersen copy.
theorem vertexMissing (delta P p : Nat)
    (cost : 14747040+10*P≤delta+18*p)
    (inside : p≤P) (orders : 10*P≤delta) :
    8192800≤delta := by omega

end Three

namespace Bridge
open Load Three

-- A table for one edge on the OPEN part of the complement.
-- The table retains only the balances obtained by reindexing flips.
-- The final inequalities are proved below, not fields of the record.
structure Table (outside closed weight through : Nat) where
  rows : List Row
  size : outside=rows.length+10*closed
  partners : Nat
  partition : weight+2*through+partners=86240
  core : total Row.c rows=2*partners
  degC : total Row.neighborC rows=3*total Row.c rows
  degT : total Row.neighborT rows=3*total Row.t rows
  second : total Row.l rows=2*total Row.z rows
  third : total Row.b rows=2*total Row.z rows

theorem pay {d P w p : Nat} (t : Table d P w p) :
    1034880+10*P≤d+12*w+24*p := by
  have h := edge t.rows t.partners t.core t.degC t.degT t.second t.third
  have a := t.size
  have b := t.partition
  omega

theorem omitted {d P p : Nat} (t : Table d P 0 p)
    (small : d≤1000000) (inside : p≤P) : 2492≤p ∧ 2492≤P := by
  have := pay t
  exact single P p d small inside (by omega)

theorem zeroCase {d w : Nat} (t : Table d 0 w 0)
    (small : d≤1000000) : 2907≤w := by
  have := pay t
  omega

-- All three tables are indexed by the same list of Petersen copies.
def count (ms : List Mark) (f : Mark → Nat) := (ms.map f).sum
def both (ms : List Mark) (f g : Mark → Nat) := count ms (fun m => f m*g m)

theorem regroup (ms : List Mark) :
    singles ms=count ms Mark.x + count ms Mark.y + count ms Mark.z ∧
    overlaps ms=both ms Mark.x Mark.y + both ms Mark.x Mark.z +
      both ms Mark.y Mark.z := by
  induction ms with
  | nil => decide
  | cons m ms ih =>
    simp only [singles,overlaps,both,count,List.map_cons,List.sum_cons] at *
    omega

theorem threeEdges {d x y z : Nat} (ms : List Mark)
    (a : Table d ms.length x (count ms Mark.x))
    (b : Table d ms.length y (count ms Mark.y))
    (c : Table d ms.length z (count ms Mark.z))
    (ab : both ms Mark.x Mark.y≤1540) (ac : both ms Mark.x Mark.z≤1540)
    (bc : both ms Mark.y Mark.z≤1540) :
    1007160≤d+4*(x+y+z) ∧
    (d≤1000000 → 1790≤x+y+z ∧ (597≤x ∨ 597≤y ∨ 597≤z)) := by
  have i := pay a
  have j := pay b
  have k := pay c
  have eq := regroup ms
  have u := allThree ms d x y z (by omega)
  omega

theorem threeMissing {d : Nat} (ms : List Mark)
    (a : Table d ms.length 0 (count ms Mark.x))
    (b : Table d ms.length 0 (count ms Mark.y))
    (c : Table d ms.length 0 (count ms Mark.z))
    (ab : both ms Mark.x Mark.y≤1540) (ac : both ms Mark.x Mark.z≤1540)
    (bc : both ms Mark.y Mark.z≤1540) : 1007160≤d := by
  have := (threeEdges ms a b c ab ac bc).1
  omega

end Bridge

namespace Energy

def sqSum (xs : List Nat) := (xs.map fun a => a*a).sum

theorem twice (x y : Nat) : x*y+y*x≤x*x+y*y := by
  rcases Nat.le_total x y with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
    omega
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
    omega

theorem rowSum (x : Nat) (xs : List Nat) :
    x*xs.sum+xs.sum*x≤xs.length*(x*x)+sqSum xs := by
  induction xs with
  | nil => simp [sqSum]
  | cons a xs ih =>
    have u := twice x a
    simp only [sqSum,List.sum_cons,List.length_cons,List.map_cons,Nat.add_mul,
      Nat.mul_add,Nat.one_mul] at *
    omega

theorem cauchy (xs : List Nat) : xs.sum*xs.sum≤xs.length*sqSum xs := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    have r := rowSum a xs
    simp only [sqSum,List.sum_cons,List.length_cons,List.map_cons,Nat.add_mul,
      Nat.mul_add,Nat.one_mul] at *
    omega

-- Off-diagonal classes, in order: incident, distance two, far.
-- The matrices C and T count core edges and legs of each state.
theorem coefficients (m a b f : Nat) :
    9*(172480*m+3080*a+55*b+2*f) + 48*(3080*a+110*b)
      +64*(172480*m+1540*a+55*b+4*f) =
      12591040*m+274120*a+9295*b+274*f := by omega

-- The scalar data U,R,H are squared norm, squared incidence norm,
-- and vertex adjacency form after centering. Here all are scaled by B.
structure Shape (m : Nat) where
  a : Nat
  b : Nat
  f : Nat
  g : Nat
  d2 : Nat
  h : Nat
  part : m+a+b+f=m*m
  adjacent : a+2*m=d2
  far : f+m+h=m*m+d2
  U : Int
  R : Int
  H : Int
  u0 : U=92625*(m:Int)-↑(m*m)
  r0 : R=92625*(d2:Int)-114*↑(m*m)
  h0 : H=92625*(h:Int)-6498*↑(m*m)
  sq1 : 0≤105*R-15*H
  sq2 : 0≤4096*U-71*R+H
  pairs : g=9*(172480*m+3080*a+55*b+2*f) + 48*(3080*a+110*b)
      +64*(172480*m+1540*a+55*b+4*f)

theorem centered {m} (t : Shape m) :
    92625*(t.g:Int)-125220480*↑(m*m)=
      12061116*t.U+255804*t.R+9021*t.H := by
  have p := t.part
  have a := t.adjacent
  have f := t.far
  have b := t.pairs.trans (coefficients _ _ _ _)
  have u := t.u0
  have r := t.r0
  have h := t.h0
  omega

theorem operatorBound (U R H : Int) (sq1 : 0≤105*R-15*H)
    (sq2 : 0≤4096*U-71*R+H) :
    12061116*U+255804*R+9021*H ≤ 12061116*U+318951*R ∧
    12061116*U+318951*R≤32473980*U := by omega

theorem bound {m} (t : Shape m) :
    92625*t.g≤50820*(m*(639*92625+1825*m)) := by
  have u := t.u0
  have r := centered t
  have c := operatorBound _ _ _ t.sq1 t.sq2
  rw [Nat.mul_add m, Nat.mul_comm m (639*92625),Nat.mul_left_comm m 1825 m]
  omega

-- xs lists 3 times the core count plus 8 times the leg count
-- in each state OUTSIDE the designated family.
theorem aggregate {m} (t : Shape m) (xs : List Nat)
    (first : xs.sum=1897280*m) (second : sqSum xs=t.g) :
    (1897280*m)*(1897280*m)≤xs.length*t.g := by
  have u := cauchy xs
  rw [first,second] at u
  exact u

theorem loss {m} (t : Shape m) (xs : List Nat)
    (first : xs.sum=1897280*m) (second : sqSum xs=t.g) :
    2464*2662660000*m≤xs.length*(639*92625+1825*m) := by
  by_cases e : m=0
  · subst m; simp
  apply Nat.le_of_mul_le_mul_left _ (show 0<50820*m by omega)
  have c := Nat.mul_le_mul_left 92625 (aggregate t xs first second)
  have d := Nat.mul_le_mul_left xs.length (bound t)
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at c d ⊢
  exact Nat.le_trans c d

theorem exampleLoss (delta : Nat) (ten : 10∣delta)
    (capacity : 2464*2662660000*10000≤delta*(639*92625+1825*10000)) :
    847238720≤delta := by omega

-- A degree cap on missing edges gives a tighter estimate.
theorem tenThousand (t : Shape 10000) (xs : List Nat)
    (deg : t.d2≤200000) (ten : 10∣xs.length)
    (first : xs.sum=1897280*10000) (second : sqSum xs=t.g) :
    1346601810≤xs.length := by
  have u := t.u0
  have r := t.r0
  have c := centered t
  have a := (operatorBound _ _ _ t.sq1 t.sq2).1
  have b := aggregate t xs first second
  have cap : t.g≤267315206153 := by omega
  have d := Nat.mul_le_mul_left xs.length cap
  omega
-- Integer normalization for the colour variance:
-- z(e) = T*w(e) - D*N, U = sum z(e)^2, g = sum (Yz)^2.
-- The last assumption is Cauchy against T*indicator - N.
theorem variance (U g n delta : Nat) (R H : Int)
    (gram : (g:Int)=12061116*(U:Int)+255804*R+9021*H)
    (s : 0≤105*R-15*H) (t : 0≤4096*(U:Int)-71*R+H)
    (cross : (22*U)*(22*U)≤(2662660000*n*delta)*g) :
    2464*U≤639*92625*86240*86240*(n*delta) := by
  by_cases h : U=0
  · subst U; simp
  have bd : g≤32473980*U := by
    have := operatorBound _ _ _ s t
    omega
  have b := Nat.le_trans cross (Nat.mul_le_mul_left _ bd)
  have align : (484*U)*U≤(32473980*2662660000*(n*delta))*U := by
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at b ⊢
    exact b
  have k := Nat.le_of_mul_le_mul_right align (show 0<U by omega)
  omega

end Energy

end S880

#print axioms S880.Frame.disjoint
#print axioms S880.Frame.blocked
#print axioms S880.Frame.twoTargets
#print axioms S880.Frame.possibleChord
#print axioms S880.Frame.fresh
#print axioms S880.Frame.noShared
#print axioms S880.Frame.only
#print axioms S880.Frame.atCore
#print axioms S880.Frame.distinct
#print axioms S880.Frame.chord
#print axioms S880.Frame.forced
#print axioms S880.Frame.newHead
#print axioms S880.Frame.differentHeads
#print axioms S880.Frame.oneWay
#print axioms S880.Frame.atMostTwo
#print axioms S880.Load.two
#print axioms S880.Load.packed
#print axioms S880.Load.sumLocal
#print axioms S880.Load.edge
#print axioms S880.Load.vertex
#print axioms S880.Load.omittedBoth
#print axioms S880.Load.edgeDeficit
#print axioms S880.Load.vertexDeficit
#print axioms S880.Load.oneMissing
#print axioms S880.Load.oneVertex
#print axioms S880.Load.star
#print axioms S880.Load.giant
#print axioms S880.Three.bits
#print axioms S880.Three.joint
#print axioms S880.Three.allThree
#print axioms S880.Three.exceptions
#print axioms S880.Three.single
#print axioms S880.Three.pair
#print axioms S880.Three.vertexMissing
#print axioms S880.Bridge.pay
#print axioms S880.Bridge.omitted
#print axioms S880.Bridge.zeroCase
#print axioms S880.Bridge.regroup
#print axioms S880.Bridge.threeEdges
#print axioms S880.Bridge.threeMissing
#print axioms S880.Energy.twice
#print axioms S880.Energy.rowSum
#print axioms S880.Energy.cauchy
#print axioms S880.Energy.coefficients
#print axioms S880.Energy.centered
#print axioms S880.Energy.operatorBound
#print axioms S880.Energy.bound
#print axioms S880.Energy.aggregate
#print axioms S880.Energy.loss
#print axioms S880.Energy.exampleLoss
#print axioms S880.Energy.tenThousand
#print axioms S880.Energy.variance
