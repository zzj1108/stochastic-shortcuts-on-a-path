import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
namespace S870

-- The distance-two layer of a Moore graph, with its rooted partition.
structure Layer (Y I : Type) where
  branch : Y → I
  A : Y → Y → Prop
  sym : ∀ {y z}, A y z → A z y
  split : ∀ {y z}, A y z → branch y ≠ branch z
  tri : ∀ {y z w}, A y z → A y w → ¬ A z w
  step : Y → I → Y
  pos : ∀ {y i}, branch y ≠ i → A y (step y i) ∧ branch (step y i) = i
  label : ∀ {y z}, A y z → step y (branch z) = z
  meet : Y → Y → Y
  uniq : ∀ {y z u v}, y ≠ z → A y u → A z u → A y v → A z v → u=v

variable {Y I : Type}
namespace Layer
variable (G : Layer Y I)

theorem same {y u v : Y} (a : G.A y u) (b : G.A y v)
    (h : G.branch u=G.branch v) : u=v :=
  (G.label a).symm.trans ((congrArg (G.step y) h).trans (G.label b))

theorem diff {y z : Y} (a : G.A y z) : y≠z :=
  fun e => G.split a (congrArg G.branch e)

def possible (K : Y → Y → Prop) (y z : Y) :=
  (∀ a, K y a → ¬K z a) ∧ (∀ a b, K y a → K a b → ¬K z b)

theorem realPossible {K : Y → Y → Prop} {y z : Y}
    (sub : ∀ {p q}, K p q → G.A p q) (adj : G.A y z)
    (left : ¬K y z) (right : ¬K z y) :
    possible K y z := by
  refine ⟨fun a h k => G.tri (sub h) adj (G.sym (sub k)),?_⟩
  intro a b h j k
  have n : a≠z := fun e => left (e ▸ h)
  have eq := G.uniq n (G.sym (sub h)) (G.sym adj) (sub j) (sub k)
  exact right (eq.symm ▸ k)

theorem force {K : Y → Y → Prop} {y z : Y}
    (sub : ∀ {p q}, K p q → G.A p q) (sym : ∀ {p q}, K p q → K q p)
    (sep : G.branch y≠G.branch z)
    (hidden : ∀ w, G.branch w=G.branch z → ¬K y w)
    (one : ∀ w, G.branch w=G.branch z → possible K y w → w=z) : G.A y z := by
  have p := G.pos sep
  have left := hidden _ p.2
  exact one _ p.2 (G.realPossible sub p.1 left (fun h => left (sym h))) ▸ p.1

-- The centre and three parents are implicit. Opposite children on the six-cycle
-- carry the same parent. These give 10 vertices and 15 edges in the rooted graph.
def Copy (u v i : I) (p q r s a d : Y) :=
  [u,v,i].Nodup ∧ [p,q,r,s,a,d].Nodup ∧
  G.branch p=u ∧ G.branch q=u ∧ G.branch r=v ∧ G.branch s=v ∧
  G.branch a=i ∧ G.branch d=i ∧
  G.A p r ∧ G.A r d ∧ G.A d q ∧ G.A q s ∧ G.A s a ∧ G.A a p

theorem different {p q : Y} (n : G.branch p≠G.branch q) : p≠q :=
  fun e => n (congrArg G.branch e)

theorem crossing {p q r s a d : Y}
    (pq : p≠q) (u : G.branch p=G.branch q) (v : G.branch r=G.branch s)
    (i : G.branch a=G.branch d)
    (pr : G.A p r) (rd : G.A r d) (dq : G.A d q)
    (qs : G.A q s) (sa : G.A s a) (ap : G.A a p) :
    G.Copy (G.branch p) (G.branch r) (G.branch a) p q r s a d := by
  have uv := G.split pr
  have ui := G.split (G.sym ap)
  have vi : G.branch r ≠ G.branch a := by rw [i];exact G.split rd
  have rs : r≠s := fun e => pq (G.same (G.sym pr) (e.symm ▸ G.sym qs) u)
  have ad : a≠d := fun e => pq (G.same ap (e.symm ▸ dq) u)
  refine ⟨?_,?_,rfl,u.symm,rfl,v.symm,rfl,i.symm,pr,rd,dq,qs,sa,ap⟩
  · simp [uv,ui,vi]
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,
      not_or,not_false_eq_true,List.nodup_nil,and_true]
    refine ⟨⟨pq,G.diff pr, G.different ?_,G.diff (G.sym ap),G.different ?_⟩,
      ⟨G.different ?_,G.diff qs,G.different ?_,G.diff (G.sym dq)⟩,
      ⟨rs,G.different vi,G.diff rd⟩,⟨G.diff sa,G.different ?_⟩,ad⟩
    · rwa [←v]
    · rwa [←i]
    · rwa [←u]
    · rwa [←u]
    · rwa [←v,←i]


def known (B : List I) (y z : Y) :=
  G.A y z ∧ (G.branch y ∈ B ∨ G.branch z ∈ B)
theorem symK {B : List I} {y z : Y} (p : G.known B y z) : G.known B z y :=
  ⟨G.sym p.1,p.2.symm⟩

-- No initial cell of another hidden branch may be ruled out wholesale.
def passes (B : List I) (y z : Y) :=
  possible (G.known B) y z ∧
  ∀ j, j ∉ B → G.branch y ≠ j → G.branch z ≠ j →
    ∃ a, G.branch a = j ∧ possible (G.known B) y a ∧
      ∀ r, G.known B z r → ¬G.known B a r

theorem initial {B : List I} {y z : Y} (a : G.A y z)
    (l : G.branch y ∉ B) (r : G.branch z ∉ B) : possible (G.known B) y z :=
  G.realPossible (fun h => h.1) a (fun f => f.2.elim l r) (fun f => f.2.elim r l)

theorem truePass {B : List I} {y z : Y} (a : G.A y z)
    (l : G.branch y ∉ B) (r : G.branch z ∉ B) : G.passes B y z := by
  refine ⟨G.initial a l r,?_⟩
  intro j m d e
  have w := G.pos d
  have out : G.branch (G.step y j) ∉ B := fun f => m (w.2 ▸ f)
  refine ⟨_,w.2,G.initial w.1 l out,?_⟩
  intro t h k
  have n : z ≠ G.step y j := fun u => e ((congrArg G.branch u).trans w.2)
  have b := G.uniq n (G.sym a) (G.sym w.1) h.1 k.1
  exact h.2.elim r (fun v => l (b.symm ▸ v))

theorem only {B : List I} {y z : Y} (l : G.branch y ∉ B) (r : G.branch z ∉ B)
    (sep : G.branch y ≠ G.branch z)
    (one : ∀ w, G.branch w=G.branch z → G.passes B y w → w=z) : G.A y z := by
  have a := G.pos sep
  exact one _ a.2 (G.truePass a.1 l (a.2.symm ▸ r)) ▸ a.1

-- Two alternatives in V and two in W. Different old coordinates can block them.
theorem twoByTwo {B : List I} {p r g a d : Y} {J : I}
    (hj : J ∉ B) (u : G.branch p≠J) (v : G.branch r≠J)
    (left : ∀ z, G.branch z=G.branch r → possible (G.known B) p z → z=r ∨ z=g)
    (right : ∀ z, G.branch z=J → possible (G.known B) p z → z=a ∨ z=d)
    (first : ∃ t, G.known B g t ∧ G.known B a t)
    (second : ∃ t, G.known B g t ∧ G.known B d t) :
    ∀ z, G.branch z=G.branch r → G.passes B p z → z=r := by
  intro z h f
  rcases left z h f.1 with ok|rfl
  · exact ok
  obtain ⟨w,e,w0,no⟩ := f.2 J hj u (h.symm ▸ v)
  rcases right w e w0 with rfl|rfl
  · obtain ⟨t,x,y⟩ := first
    exact False.elim (no t x y)
  · obtain ⟨t,x,y⟩ := second
    exact False.elim (no t x y)

theorem detect {B : List I} {p q r s a d : Y}
    (pq : p≠q) (u : G.branch p=G.branch q) (v : G.branch r=G.branch s)
    (i : G.branch a=G.branch d) (dif : G.branch p≠G.branch r)
    (rd : G.known B r d) (dq : G.known B d q)
    (sa : G.known B s a) (ap : G.known B a p)
    (hp : G.branch p ∉ B) (hr : G.branch r ∉ B)
    (one : ∀ w, G.branch w=G.branch r → G.passes B p w → w=r)
    (two : ∀ w, G.branch w=G.branch s → G.passes B q w → w=s) :
    G.Copy (G.branch p) (G.branch r) (G.branch a) p q r s a d :=
  G.crossing pq u v i (G.only hp hr dif one) rd.1 dq.1
    (G.only (u ▸ hp) (v ▸ hr) (by rwa [←u,←v]) two) sa.1 ap.1


def Full := ∀ {y z}, G.branch y ≠ G.branch z → ¬G.A y z →
   G.A y (G.meet y z) ∧ G.A z (G.meet y z)

def route (y z : Y) (i j : I) :=
  G.branch y≠i ∧ G.branch z≠j ∧ G.A (G.step y i) (G.step z j)

theorem routeUnique {y z : Y} {i j l : I} (b : G.branch z≠i)
    (p : G.route y z i j) (q : G.route y z i l) : j=l := by
  have n : G.step y i ≠ z := fun e => b (e ▸ (G.pos p.1).2)
  have h := G.uniq n p.2.2 (G.pos p.2.1).1 q.2.2 (G.pos q.2.1).1
  exact (G.pos p.2.1).2.symm.trans ((congrArg G.branch h).trans (G.pos q.2.1).2)

theorem reverse {y z : Y} {i j : I} (p : G.route y z i j) : G.route z y j i :=
  ⟨p.2.1,p.1,G.sym p.2.2⟩

theorem routeMove {y z : Y} {i j : I} (p : G.route y z i j) : i≠j :=
  fun e => G.split p.2.2 ((G.pos p.1).2.trans (e.trans (G.pos p.2.1).2.symm))

-- Fix the initial point and two consecutive arcs. Their three labels identify z.
theorem collision {y z w : Y} {i j l : I}
    (p : G.route y z i j) (q : G.route y z j l)
    (r : G.route y w i j) (s : G.route y w j l) : z=w := by
  have a := G.same p.2.2 r.2.2 ((G.pos p.2.1).2.trans (G.pos r.2.1).2.symm)
  have b := G.same q.2.2 s.2.2 ((G.pos q.2.1).2.trans (G.pos s.2.1).2.symm)
  have n : G.step z j ≠ G.step z l := fun e => G.routeMove q
    ((G.pos p.2.1).2.symm.trans ((congrArg G.branch e).trans (G.pos q.2.1).2))
  exact G.uniq n (G.sym (G.pos p.2.1).1) (G.sym (G.pos q.2.1).1)
    (G.sym (a.symm ▸ (G.pos r.2.1).1)) (G.sym (b.symm ▸ (G.pos s.2.1).1))

-- The branch of the unique common neighbour defines the next letter.
def next (y z : Y) (i : I) := G.branch (G.meet (G.step y i) z)

theorem path (rich : G.Full) {y z : Y} {i : I} (a : G.branch y≠i) (b : G.branch z≠i)
    (c : ¬ G.A z (G.step y i)) : G.route y z i (G.next y z i) := by
  have f := rich (y:=G.step y i) (z:=z)
    (fun e => b (e.symm.trans (G.pos a).2)) (fun t => c (G.sym t))
  exact ⟨a,G.split f.2,by unfold next;rw [G.label f.2];exact f.1⟩

theorem interior {y z : Y} {i j : I} (na : ¬G.A y z)
    (p : G.route y z i j) : G.branch y≠j ∧ ¬ G.A y (G.step z j) := by
  have e := (G.pos p.1).1
  exact ⟨fun h => na (G.sym ((G.same (G.sym e) p.2.2
    (h.trans (G.pos p.2.1).2.symm)).symm ▸ (G.pos p.2.1).1)),
    G.tri (G.sym e) p.2.2⟩

theorem transport (rich : G.Full) {y z : Y} {i : I} (sep : G.branch y≠G.branch z)
    (na : ¬G.A y z) (a : G.branch y≠i) (b : G.branch z≠i)
    (c : G.branch (G.meet y z)≠i) :
    G.route y z i (G.next y z i) ∧ G.next y z i≠i ∧
    G.branch y≠G.next y z i ∧ G.branch z≠G.next y z i ∧
    G.branch (G.meet y z)≠G.next y z i ∧ G.next z y (G.next y z i)=i := by
  have f := rich sep na
  have no : ¬G.A z (G.step y i) := by
    intro g
    have h := G.uniq (fun e => sep (congrArg G.branch e)) f.1 f.2 (G.pos a).1 g
    exact c ((congrArg G.branch h).trans (G.pos a).2)
  have p := G.path rich a b no
  have g := G.interior na p
  refine ⟨p,Ne.symm (G.routeMove p),g.1,p.2.1,?_,
    G.routeUnique g.1 (G.path rich p.2.1 g.1 g.2) (G.reverse p)⟩
  intro h
  exact g.2 (G.same f.2 (G.pos p.2.1).1 (h.trans (G.pos p.2.1).2.symm) ▸ f.1)


def FalseCell (B : List I) (p z : Y) :=
  G.branch p≠G.branch z ∧ G.branch z ∉ B ∧ ¬ G.A p z ∧ possible (G.known B) p z

theorem shadow (rich : G.Full) (B : List I) (nd : B.Nodup) {p z : Y}
    (l : G.branch p ∉ B) (r : G.branch z ∉ B) (sep : G.branch p≠G.branch z)
    (na : ¬G.A p z) (a : G.passes B p z) :
    ∃ L : List Y, (L.map G.branch).Nodup ∧ L.length=B.length+1 ∧
      ∀ y ∈ L, G.FalseCell B p y := by
  have m := rich (Ne.symm sep) (fun e => na (G.sym e))
  have miss : G.branch (G.meet z p) ∉ B := by
    intro t
    exact a.1.1 _ ⟨m.2,Or.inr t⟩ ⟨m.1,Or.inr t⟩
  let f := G.next z p
  have leg : ∀ i ∈ B, G.route z p i (f i) ∧ G.branch z≠f i ∧ G.branch p≠f i ∧
      G.next p z (f i)=i := by
    intro i hi
    have t := G.transport rich (Ne.symm sep) (fun k => na (G.sym k))
      (show G.branch z≠i from fun e => r (e.symm ▸ hi))
      (fun e => l (e.symm ▸ hi)) (fun e => miss (e.symm ▸ hi))
    exact ⟨t.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.2⟩
  have extra : ∀ i ∈ B, ∃ y, G.branch y=f i ∧ G.FalseCell B p y := by
    intro i hi
    obtain ⟨e,b,c,_⟩ := leg i hi
    have x := G.pos e.1
    have y := G.pos c
    have xK : G.known B z (G.step z i) := ⟨x.1,Or.inr (x.2.symm ▸ hi)⟩
    have tK : G.known B (G.step p (f i)) (G.step z i) := ⟨G.sym e.2.2,Or.inr (x.2.symm ▸ hi)⟩
    have out : f i ∉ B := fun j => a.1.2 _ _ ⟨y.1,Or.inr (y.2.symm ▸ j)⟩ tK xK
    obtain ⟨w,o,pw,free⟩ := a.2 (f i) out c b
    refine ⟨w,o,by rwa [o],by rwa [o],?_,pw⟩
    intro h
    have eq := G.same h y.1 (o.trans y.2.symm)
    exact free _ xK (eq.symm ▸ tK)
  suffices ∀ C : List I, C.Nodup → (∀ i ∈ C, i ∈ B) →
      ∃ L : List Y, (L.map G.branch).Nodup ∧ L.length=C.length+1 ∧
        (∀ y ∈ L, G.FalseCell B p y) ∧
        (∀ y ∈ L, G.branch y=G.branch z ∨ ∃ i ∈ C, G.branch y=f i) by
    obtain ⟨L,w,b,c,_⟩ := this B nd (fun _ h => h)
    exact ⟨L,w,b,c⟩
  intro C
  induction C with
  | nil =>
    intro _ _
    refine ⟨[z],by simp,by simp,?_,by simp⟩
    intro y h
    have eq : y=z := by simpa using h
    exact eq.symm ▸ (show G.FalseCell B p z from ⟨sep,r,na,a.1⟩)
  | cons i C ih =>
    intro n h
    have q := List.nodup_cons.mp n
    have ib := h i (by simp)
    have cb := fun j t => h j (List.mem_cons_of_mem _ t)
    obtain ⟨L,u,v,w,k⟩ := ih q.2 cb
    obtain ⟨y,hy,fy⟩ := extra i ib
    refine ⟨y::L,List.nodup_cons.mpr ⟨?_,u⟩,by simp [v],?_,?_⟩
    · intro e
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp e
      rcases k x hx with g|⟨j,t,rj⟩
      · exact (leg i ib).2.1 (g.symm.trans (eq.trans hy))
      · have t0 := congrArg (G.next p z) (hy.symm.trans (eq.symm.trans rj))
        rw [(leg i ib).2.2.2,(leg j (cb j t)).2.2.2] at t0
        exact q.1 (t0.symm ▸ t)
    · intro g e
      rcases List.mem_cons.mp e with rfl|b
      · exact fy
      · exact w g b
    · intro g e
      rcases List.mem_cons.mp e with rfl|b
      · exact Or.inr ⟨i,by simp,hy⟩
      rcases k g b with c|⟨j,jc,yj⟩
      · exact Or.inl c
      exact Or.inr ⟨j,List.mem_cons_of_mem i jc,yj⟩
end Layer

namespace Polynomial
-- Polynomial encoding at X=2^64. In the indicated range there are no carries.
def X : Nat := 18446744073709551616
def Q (n : Nat) : Nat :=
  if n==0 then 1 else if n<3 then 0 else
  let g := 1+4*X+2*X^2
  if n==3 then 1+3*X else
  let l := (n-4)/4
  let v := match n%4 with
    | 0 => g
    | 1 => 1+5*X+5*X^2
    | 2 => 1+6*X+9*X^2+2*X^3
    | _ => 1+7*X+14*X^2+7*X^3
  (g^l)*v
def upper (n d : Nat) : Nat :=
  if d==0 then Q n else
  if n≤d then (1+X)^n else
  if n==d+1 then (1+X)^(d-1)*(1+2*X) else
  if n==d+2 then (1+X)^(d-1)*(1+3*X+X^2) else
  (1+X)^d * Q (n-d)
def entry (k b c t : Nat) : Nat :=
  let n := 54-3*k+c
  let v := (1+2*X)^t * upper (n-2*t) (k-c)
  (v >>> (64*(b-k))) % X
def test (k b A B C : Nat) : Bool :=
  (List.range (k+1)).all fun c =>
    (List.range ((54-3*k+c)/2+1)).all fun t =>
      entry k b c t ≤ A+B*c+C*t

theorem useEntry (k b A B C c t : Nat) (cert : test k b A B C = true)
    (f : c≤k) (g : 2*t≤54-3*k+c) : entry k b c t ≤ A+B*c+C*t := by
  unfold test at cert
  have a := List.all_eq_true.mp cert c (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp a t (List.mem_range.mpr (by omega)))

-- A single comparison of all base-X coefficients by high guard bits.
def guard : Nat := ((X^55-1)/(X-1)) * (X/2)
def below (r s : Nat) : Bool := ((guard+s-r) &&& guard)==guard
def fib (x y : Nat) : Nat → Nat
  | 0 => x
  | n+1 => fib y (y+X*x) n
def cycles (n : Nat) : Bool :=
  (List.range (n-2)).all fun u => below (fib 2 1 (u+3)*Q (n-u-3)) (Q n)
def paths (d n : Nat) : Bool :=
  below (upper n d) (upper n (d+1)) &&
  (List.range n).all (fun u => below (fib 1 (1+X) (u+1)*upper (n-u-1) d) (upper n (d+1)))
set_option maxHeartbeats 20000000 in
theorem cycleRows : (List.range 55).all cycles = true := by decide +kernel
set_option maxHeartbeats 20000000 in
theorem pathRow : (List.range 52).all (paths 0) = true := by decide +kernel
theorem fit16 : test 1 16 12214313856 4452682880 9096300544 = true := by decide +kernel
theorem fit17 : test 1 17 10684047616 4223059456 12815490688 = true := by decide +kernel
theorem fit18 : test 1 18 7734510080 3311880704 15326716416 = true := by decide +kernel
theorem fit19 : test 1 19 4606764800 2137673472 15492176128 = true := by decide +kernel
theorem fit20 : test 1 20 2238356736 1127236352 13135040512 = true := by decide +kernel
theorem fit21 : test 1 21 876575744 480263168 9232954368 = true := by decide +kernel
theorem fit22 : test 1 22 271963648 162646528 5289078784 = true := by decide +kernel
end Polynomial

namespace Count
open Polynomial
structure Event where
  c : Nat
  t : Nat
  w : Nat
def add (l : List Event) (f : Event → Nat) := (l.map f).sum

theorem major (l : List Event) (A B C : Nat)
    (bound : ∀ e ∈ l, e.w≤A+B*e.c+C*e.t) :
    add l Event.w ≤ A*l.length+B*add l Event.c+C*add l Event.t := by
  induction l with
  | nil => simp [add]
  | cons v l ih =>
    have h := bound v (by simp)
    have u := ih (fun e j => bound e (List.mem_cons_of_mem _ j))
    unfold add at *
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add]
    omega


theorem budget16 (l : List Event) (size : l.length ≤ 2970)
    (seed : add l Event.c ≤ 55) (swap : add l Event.t ≤ 1485)
    (w : ∀ e ∈ l, e.c≤1 ∧ 2*e.t≤51+e.c ∧ e.w≤entry 1 16 e.c e.t) :
    add l Event.w ≤ 50029416018560 := by
  have u := major l 12214313856 4452682880 9096300544 (by
    intro e he
    obtain ⟨a,d,h⟩ := w e he
    exact Nat.le_trans h (useEntry 1 16 _ _ _ _ _ fit16 a d))
  omega

theorem detect16 (x y good : Nat) (r : 17*x ≤ 50029416018560) (s : 17*y ≤ 50029416018560)
    (cover : 8654327655120 ≤ good+x+y) :
    47064738099920 ≤ 17*good := by omega

theorem budget17 (l : List Event) (size : l.length ≤ 2970)
    (seed : add l Event.c ≤ 55) (swap : add l Event.t ≤ 1485)
    (w : ∀ e ∈ l, e.c≤1 ∧ 2*e.t≤51+e.c ∧ e.w≤entry 1 17 e.c e.t) :
    add l Event.w ≤ 50994893361280 := by
  have u := major l 10684047616 4223059456 12815490688 (by
    intro e he
    obtain ⟨a,d,h⟩ := w e he
    exact Nat.le_trans h (useEntry 1 17 _ _ _ _ _ fit17 a d))
  omega

theorem detect17 (x y good : Nat) (r : 18*x ≤ 50994893361280) (s : 18*y ≤ 50994893361280)
    (cover : 21094923659355 ≤ good+x+y) :
    277718839145830 ≤ 18*good := by omega

theorem budget18 (l : List Event) (size : l.length ≤ 2970)
    (seed : add l Event.c ≤ 55) (swap : add l Event.t ≤ 1485)
    (w : ∀ e ∈ l, e.c≤1 ∧ 2*e.t≤51+e.c ∧ e.w≤entry 1 18 e.c e.t) :
    add l Event.w ≤ 45913822254080 := by
  have u := major l 7734510080 3311880704 15326716416 (by
    intro e he
    obtain ⟨a,d,h⟩ := w e he
    exact Nat.le_trans h (useEntry 1 18 _ _ _ _ _ fit18 a d))
  omega

theorem detect18 (x y good : Nat) (r : 19*x ≤ 45913822254080) (s : 19*y ≤ 45913822254080)
    (cover : 47153358767970 ≤ good+x+y) :
    804086172083270 ≤ 19*good := by omega

theorem budget19 (l : List Event) (size : l.length ≤ 2970)
    (seed : add l Event.c ≤ 55) (swap : add l Event.t ≤ 1485)
    (w : ∀ e ∈ l, e.c≤1 ∧ 2*e.t≤51+e.c ∧ e.w≤entry 1 19 e.c e.t) :
    add l Event.w ≤ 36805545047040 := by
  have u := major l 4606764800 2137673472 15492176128 (by
    intro e he
    obtain ⟨a,d,h⟩ := w e he
    exact Nat.le_trans h (useEntry 1 19 _ _ _ _ _ fit19 a d))
  omega

theorem detect19 (x y good : Nat) (r : 20*x ≤ 36805545047040) (s : 20*y ≤ 36805545047040)
    (cover : 96926348578605 ≤ good+x+y) :
    1864915881478020 ≤ 20*good := by omega

theorem budget20 (l : List Event) (size : l.length ≤ 2970)
    (seed : add l Event.c ≤ 55) (swap : add l Event.t ≤ 1485)
    (w : ∀ e ∈ l, e.c≤1 ∧ 2*e.t≤51+e.c ∧ e.w≤entry 1 20 e.c e.t) :
    add l Event.w ≤ 26215452665600 := by
  have u := major l 2238356736 1127236352 13135040512 (by
    intro e he
    obtain ⟨a,d,h⟩ := w e he
    exact Nat.le_trans h (useEntry 1 20 _ _ _ _ _ fit20 a d))
  omega

theorem detect20 (x y good : Nat) (r : 21*x ≤ 26215452665600) (s : 21*y ≤ 26215452665600)
    (cover : 183649923622620 ≤ good+x+y) :
    3804217490743820 ≤ 21*good := by omega

theorem budget21 (l : List Event) (size : l.length ≤ 2970)
    (seed : add l Event.c ≤ 55) (swap : add l Event.t ≤ 1485)
    (w : ∀ e ∈ l, e.c≤1 ∧ 2*e.t≤51+e.c ∧ e.w≤entry 1 21 e.c e.t) :
    add l Event.w ≤ 16340781670400 := by
  have u := major l 876575744 480263168 9232954368 (by
    intro e he
    obtain ⟨a,d,h⟩ := w e he
    exact Nat.le_trans h (useEntry 1 21 _ _ _ _ _ fit21 a d))
  omega

theorem detect21 (x y good : Nat) (r : 22*x ≤ 16340781670400) (s : 22*y ≤ 16340781670400)
    (cover : 321387366339585 ≤ good+x+y) :
    7037840496130070 ≤ 22*good := by omega

theorem budget22 (l : List Event) (size : l.length ≤ 2970)
    (seed : add l Event.c ≤ 55) (swap : add l Event.t ≤ 1485)
    (w : ∀ e ∈ l, e.c≤1 ∧ 2*e.t≤51+e.c ∧ e.w≤entry 1 22 e.c e.t) :
    add l Event.w ≤ 8670959587840 := by
  have u := major l 271963648 162646528 5289078784 (by
    intro e he
    obtain ⟨a,d,h⟩ := w e he
    exact Nat.le_trans h (useEntry 1 22 _ _ _ _ _ fit22 a d))
  omega

theorem detect22 (x y good : Nat) (r : 23*x ≤ 8670959587840) (s : 23*y ≤ 8670959587840)
    (cover : 520341450264090 ≤ good+x+y) :
    11950511436898390 ≤ 23*good := by omega
-- Aggregate lower and upper bounds for a list of detection counts,
-- one for each (copy, root, marked parent) incidence.
theorem aggregate (l : List Nat) (a d m : Nat)
    (lo : ∀ v ∈ l, a ≤ d*v) (hi : ∀ v ∈ l, v ≤ m) :
    a*l.length ≤ d*l.sum ∧ l.sum ≤ m*l.length := by
  induction l with
  | nil => simp
  | cons v t ih =>
    obtain ⟨p,q⟩ := ih (fun x h => lo x (List.mem_cons_of_mem _ h))
      (fun x h => hi x (List.mem_cons_of_mem _ h))
    have f := lo v (by simp)
    have g := hi v (by simp)
    simp only [List.length_cons, List.sum_cons, Nat.mul_add, Nat.mul_one]
    omega

theorem globalBounds (l : List Nat) (a d m P : Nat) (size : l.length=30*P)
    (lo : ∀ v ∈ l, a ≤ d*v) (hi : ∀ v ∈ l, v ≤ m) :
    a*(30*P) ≤ d*l.sum ∧ l.sum ≤ m*(30*P) := by
  rw [←size]
  exact aggregate l a d m lo hi

theorem claw20 (n T : Nat) (cap : n≤28)
    (lo : 3804217490743820*n ≤ 21*T) (hi : T ≤ 183649923622620*n) :
    n = (T+183649923622619)/183649923622620 := by omega

-- Failures at a root, using the three-block split into sets of size 19.
theorem rootLoss (N mono bad : Nat)
    (colour : 1540*mono=153*N)
    (rate : 1938526971572100*bad ≤ 73611090094080*(N-mono)) :
    500*(mono+bad) ≤ 67*N := by omega

theorem capacity (P : Nat) (inc : 10*P ≤ 3250*29260*28) : P ≤ 266266000 := by omega
theorem tenRoots : 2*266266000*67^10 < 500^10 := by decide +kernel

-- Arbitrary finite tables. Rows = copies, columns = tuples of root partitions.
variable {C T : Type}
def weight (l : List C) (f : C → Nat) := (l.map f).sum
theorem transpose (l : List C) (k : List T) (f : C → T → Nat) :
    weight l (fun c => weight k (f c)) = weight k (fun t => weight l (fun c => f c t)) := by
  induction l with
  | nil =>
    induction k with
    | nil => rfl
    | cons v k ih => simpa [weight] using ih
  | cons c l ih =>
    change weight k (f c) + weight l (fun x => weight k (f x)) = _
    rw [ih]
    clear ih
    induction k with
    | nil => rfl
    | cons v k hk =>
      unfold weight at *
      simp only [List.map_cons,List.sum_cons] at *
      omega

theorem fewMisses (l : List C) (k : List T) (f : C → T → Nat)
    (cap : l.length ≤ 266266000)
    (fail : ∀ c ∈ l, 500^10*weight k (f c) ≤ 67^10*k.length)
    (pos : 0<k.length) :
    2 * weight k (fun t => weight l (fun c => f c t)) < k.length := by
  rw [←transpose]
  have h : 500^10 * weight l (fun c => weight k (f c)) ≤ 67^10*k.length*l.length := by
    clear cap
    induction l with
    | nil => simp [weight]
    | cons c l ih =>
      have a := fail c (by simp)
      have b := ih (fun x e => fail x (List.mem_cons_of_mem _ e))
      unfold weight at *
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega
  have p := Nat.mul_le_mul_left (67^10*k.length) cap
  rw [Nat.mul_comm (67^10*k.length) 266266000] at p
  omega

theorem cover (l : List C) (k : List T) (f : C → T → Nat)
    (cap : l.length ≤ 266266000)
    (fail : ∀ c ∈ l, 500^10*weight k (f c) ≤ 67^10*k.length)
    (pos : 0<k.length) :
    ∃ t ∈ k, weight l (fun c => f c t) = 0 := by
  have h := fewMisses l k f cap fail pos
  apply Classical.byContradiction
  intro neg
  have p : k.length ≤ weight k (fun t => weight l (fun c => f c t)) := by
    clear pos fail h
    induction k with
    | nil => simp [weight]
    | cons v k ih =>
      have a : weight l (fun c => f c v) ≠ 0 := fun e => neg ⟨v,by simp,e⟩
      have b := ih (fun ⟨u,r,s⟩ => neg ⟨u,List.mem_cons_of_mem _ r,s⟩)
      unfold weight at *
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  omega
end Count

namespace Data
structure Join where
  b : Nat
  h : Nat
  p : Nat
  q : Nat
  r : Nat
  s : Nat
  g : Nat
  a : Nat
  d : Nat
  i : Nat
  j : Nat
  old : List Nat
  u : List Nat
  v : List Nat
  w : List Nat
  left : Nat
  right : Nat
  other : Nat

def readAt (p : List Nat) (i x : Nat) := (p[i]?.getD 0 >>> (6*x)) % 64
def rank (b i j : Nat) := i*(2*b-i-1)/2+j-i-1
def block (D : Join) (T : List Nat) (x r s word y : Nat) : Bool :=
  let i := (word >>> (8*y+4)) % 16
  let j := (word >>> (8*y)) % 16
  let u := readAt D.u i x
  let v := readAt T j y
  y==r || y==s || (i<D.b && j<D.b && u<56 && v<56 &&
    (if i==j then u==v else
     if i<j then readAt D.old (rank D.b i j) u == v
     else readAt D.old (rank D.b j i) v == u))
def valid (D : Join) : Bool :=
  D.h<D.b && D.i<D.b && D.j<D.b && D.i != D.j &&
  [D.p,D.q,D.r,D.s,D.g,D.a,D.d].all (fun t => t<56) &&
  D.p != D.q && D.r != D.s && D.g != D.r && D.g != D.s && D.a != D.d &&
  D.old.length==D.b*(D.b-1)/2 && D.u.length==D.b &&
  D.v.length==D.b && D.w.length==D.b &&
  readAt D.u D.h D.p == readAt D.v D.h D.s &&
  readAt D.u D.h D.q == readAt D.v D.h D.r &&
  readAt D.u D.h D.p != readAt D.u D.h D.q &&
  readAt D.v D.i D.g == readAt D.w D.i D.a &&
  readAt D.v D.j D.g == readAt D.w D.j D.d &&
  (List.range 56).all (block D D.v D.p D.r D.g D.left) &&
  (List.range 56).all (block D D.v D.q D.s D.s D.right) &&
  (List.range 56).all (block D D.w D.p D.a D.d D.other)

def d3 : Join where
  b := 10
  h := 6
  p := 33
  q := 10
  r := 54
  s := 34
  g := 27
  a := 15
  d := 33
  i := 8
  j := 0
  old := [115645990684657488719537007166251686593800244478892473979248275263185879933765269685304857467128131713,122173025115015019295965294467893219000588624376745181231002176961113867500757078527326776843865694272,57335672497389211550638683782369645355377099449139247157634412910168812773469322316237984522965124425,66310884628226189509901332469454962387059235331975935583646218803965525481126948604863948653207265863,56580007728225890949744854714657615538966227269866194552716364633521967248459741923351188232383000779,55285030564764508405631167343555747988059401440418916785719699570648858692572507667884739810821411522,99295732431962452185301196604061771896324560501458847113206878571554002157608490892752757242399715334,80033968809123863678029534170369308361510121823599910072062875915329694087645726026310890553849438577,108797636199335579870045581516143145148210832204404187565250064789839389367953569324703227289351225603,122173025115015019295965294467893219000588624376745181231002176961113867500757078527326776843865694272,68765756805870230896633945710080797649736183465146427984562928502790968562308224785241548485954652930,60602343672414175407634034242418979042529483503756912833342695693637724149898654780720279582121685185,103921215202195870490490769125217638687758665744763796921362093455779441808591363250582774712616616071,60598600120113757120632816416216236765685418443406150445419854974924573198101381523339449378449928562,67389488739820666987473352100145655964274296150597104251586391038006020148462467706941565476011553352,112075878289373067347542950287932018759754831826014372915155044743318769234558369249378675478282801546,93355595222657418575877069324523655061512566850811866878642760515286884782176825858207296135624954564,72960424249066933165596029119216433689857964842858524915512462043322837431128801757835230278618718272,13522767731775674141341005519683480718974864410296809548778099641430414109445030179460881351594221632,69337574472515295426321710788265647321368365705400005392598682775066739388606226809378312166623160384,32239265510397590177111407713608421527494543520726319970936652839779322063170083464146709271800455232,68497189441371442674362101463580654184526308930689481747418362449979094139716366472495694196002185280,60035818897982685376618529665855989763574242758480126906040677661308035041948464320050656237634199662,58397595155121806441415605120247315644952606681549501735286844227492413654592439051981533857893326912,106440682286748476952447192724181993861757028574610838283477527390278221003522390754815892263641570549,3947598480693789192598438463597111653411276379127552458302888223906313822203204526727936109435262922,39407619519022994458561522252758276409852958470453304952793906727482248606243711287608431049560708790,32254633710739091871445221232877793304840434746079140151693682286978838661751036044675337156263639768,41166219019266523952961829241959360039938374026085058366481016560321434434221575572570068324438558561,90785065198159661633923202417675092885982872836971795598998436395949659815260707481822138094112138743,103987642883774172761771624132735985304491591913620464480894919000204737784179669387447533176742324888,110774686699052685486340241754457857969182002155851064976995984644270038489024323605610850037619938497,120591471815176153111008522508086836204123858637774668214025666951123228672732744674157800664888824016,114463846701546786989160447184743102426864764284937149211222788199608598757559995580908877002741540037,44349692145129746693606886520021606956752363063062672787073825632339680458448513864993744626474482929,83207755208066004437465708315404025486758835928934505254497021930424384422836697290941582640340468118,46795809250675993562185707828052519891318363975186418605120319599364656596488085673827038901870963100,92439474276286784043208952947702028554735738402635732354793390548538153020500454045130811471291256916,121187596475351937814077716067572586544098578162396256853012482273122732797693098251420950492512834166,22436028396902806671106883634961828400443040636182757466899782219666070346839348107159003925178802540,27411013697093869115254107497405267812281457689016743550930336985322984211545374842456503297754645669,51310986046734808979162732088852114801068044172850952989293359100427717596101841679875999760625540261,46710906305913243794055387334288157632763004274251023850065909868033317452873049729258700036214255762,116252986549378104321461737182504060071036261231236106053832718409326747886459207400782761048236216839,64047638132867517931480955410781789526683515729515364972686489869913702098473869580596144545116003624]
  u := [114459252054822364681344074189106042424172873471460396760468219817872008392749241064226857612884892142,86776095153694093360532871620044987361526638722276372361931055292601237045728248256937474133587487561,10056499333759750747289228999685573122658985294651748177816435685092612489621169599355919444077128368,120559010227842881436523197139853500948781418838933341640671411438349073173397396434072617533000733106,57743123617439314571391639507310734451471453886280355574853809010778276557848896277688310486524344584,74642473891293879932494611034813001526129645778966659233381099697858552048624347712751150246861121266,36205640662785256765307411345338246846301531001724032911490181460415667295944746418694319166235955415,68470562286475832694964984141399755635158450152686389184659349034577026176086448143514727414583207192,76219027650935511292839650451321445670242159342020247137051585639561618925843740434228164800884569963,24327661998955941541869567167370455894728716265606163470498187351444867946338038297443566076872060185]
  v := [24632109388055075806276652166555337603961606216803939999579781673499944902589839477206459534081884406,41133271909191079450322381150131087774942626765164801806932704253932029556533819904740480622695318498,7255241539408224621459354700015682500841223048462366726664400587220455974861631193456811881278656904,5138962319715976113569108140423984622313689530595947557900468014685973624940525906839829116070806816,10228082187826546423668322754751008904294985022551608841096467601577585573762537385672795745062671662,87185378860950032451138682084673420908748924363855006087492490300534554508796501605940885026379477972,69086604496585225527302164680621523865733823709558451556433885329445140313127776016559050467560180246,4425635107595249744124097707122073803381445998903497101674586269540578365814938873623436264915940690,99195147902559660872957987099950999236501138034477273721651811141153881332984848060412977581061434662,104511192578646105889002719293258283056780117941457387550921099340211060435835404730116036855067346628]
  w := [82505888529100819017081808634154683410077455130945567663467588837630140844025816278071994450550064396,46182388097598294463751769427402733219818246348514313846172617515381764206561522478911158204469139237,29596392490679150977309791944728902328686139196094301950310366777978150808518433305197130812991538791,3781557347478097841471392232649927575838160931482669703540247042872075097864608566409204359584848014,109961536075782384489670649335980066893914980644918263791712932301151970683847895113266080646660436355,62876338826253515833912197537495195214963511210555023812479337011465118162200677489034533969050146935,22333143095746382429493184546155354713935213067813132783634706210299097295152112115138771692207363254,99732134574593890389901748829675723455120819942030474606383443469527427037121307978284988744330924054,97554918457188742153304370072627539528452801978004257900220231733552962692987299558578788358685888520,27802558650672459090071597050586676859878861630339310700995449760223218592390557383858423472754979844]
  left := 249852892333000531622874979431997360842122387842497262564490980470844105799932810980258424258294514574955500917979548482149725604222997
  right := 282002868299399322909450657115452522203573124933052997179933265325109667833827474057813371487024723903384201284587259890512774331117575
  other := 71882943108599015533674412955864930880842946544408465252922630173452116965750071726151633837087578001402600002389208674933438000874280
theorem forced3 : valid d3 = true := by decide +kernel
def d4 : Join where
  b := 9
  h := 2
  p := 4
  q := 49
  r := 48
  s := 3
  g := 44
  a := 4
  d := 50
  i := 4
  j := 0
  old := [115645990684657488719537007166251686593800244478892473979248275263185879933765269685304857467128131713,122173025115015019295965294467893219000588624376745181231002176961113867500757078527326776843865694272,55244282879147325152672665996733614699344094609583559821217392541180017016387139142109162382969331917,82624964002612164773085274854520288947812052147129571535267722069116608884332581692554788208207486991,60813008692586346511147495100535880679242555002998695281304222621755457335304270091095771132639843270,121845583777100032467548290926433211810730158459600070873808471849008192203584649323151593384061465410,60174662461131444935626946461361075110906630688905375711449666413629098632212142935108211614519968007,101927902677420278916476184757700350642832373857427248734992005167939044709957347843343145491531563331,122173025115015019295965294467893219000588624376745181231002176961113867500757078527326776843865694272,121891547035267218892976494101587795766022855185111479473657638141815900495946199448789209909665218689,114682952256924299210634528585722322879797660946762344193798328708819525958398154639015974786239312268,46736078001012246073513583700201798941099423431012832720998623949593867060708366068787212583978979534,47602303625850104483467145670202509463851753017394813031493158309462839617512165572941538397538222407,95368761464098612764060559918622408745401870412886318309829396979244636498219716750562021407992083396,117351850880399487307191463595950733640352373561591334125358382474857425628313393056325898755202413378,51221864159204710162768170801692257953904794874160981675931489310764136967919137789664558584242643008,47554885852921485381573259079885464922577843386164992368912824257412664123508434206823387768843673664,99890255553128354190744295246730960051691690737755830095113776381517257035275897355252919745626513472,114335895028781323504668553146372290168177508357240941429127370366316875659483542271273822672124649536,106744741166253533110619200485847898313874792358342722599287305604143576429334277736684000442533552192,36383055219236615375860206568525829224843998057053131526110134600753506570363033855925931036270927936,43885535227317248470114754641194336329528791307016298230988206473029596826174562683935035725467705499,63749304077157617854992920450910940840209021532171327449377215146534731790158699311471405335947046049,81212219820203448125975171506611019512065037838049669965701401177999228473231950811237857342571852891,14765261443032602136051034617565451663699890846708090705136294135151172563040181747612018033997777307,68776407799699722899682387681973458561551384210508209273101819874084664203243759249718657898417838086,97355290023840986915827383193585219882441729853902705216351749830719529783700879150705173759392150924,7426428706928915463777709044205551203225441050412870141076806394837550183628895509695696065587467924,52975326107920808309434224219209376289733978810590541635136854719369016929988574937218584949211428581,61330741673248941786645112816687627816094904926763777459926087315565356670501174581491346792021691214,101199601616507787183843056723193046758685427695663708598154150960857750398228376616631833195203159257,34212759766946958132379287504328948864354735223804408336159085675453783200795980291197103630243796464,30913317240997418463814744637898040087752439418392967739359128465858620502524450867828382430738873077,40413597204557428415735693822734378156779769921358504806717505343245562048682886621992536719716726060,12721478481715793633992564837077537382727321571912400130987709770297762719577546909287134703779605977,52709933446904019997607129735268412003853882061909119507146212037980997274552399400999545647092311821]
  u := [109003829677605406922346517215370550313595357069213861272494757299379173287427234834949658148366611150,67355687541639314675156271428351823637550123383227418378551941748624609740425240222345787419658074597,69466313704960788108612982852535417817884189279205396277031011195000290112336815835010996658751024564,81743495147238742682290566121820495729023253537753367852235934246528285757141187793093634839853824809,29331403904660687336465952873426551358540449751412499535451903687617427342543009163698473666623914063,112755785569186396106287872069680071064170170902067108259474299840649272672762863620469711473486289524,40299044862751220904747859376256415971341298684557078516371495807762473465350524455878788078579503706,81375601391302534128951091450955163520991781206607712596086909048182023566101311306684116078120946742,43752387023976605607304849458182865076695730282744067448944584479069347532536726413058994480000117397]
  v := [31844026584216504994503703503104392871572855872416481905614967190007378453849137904928815869059011570,8927063654016082580178923130856048281860538968902232153105073232750782132933146405186305363246015627,116917081344212076896384947936719533025665204054409218151237448641850543526145941420286901863067334311,106875983992236634320757023071586610893129919117664958861032357279481595171643800665710572437262924573,109612678218192967155520201819369712493729747097941456604068961866609137249854339362127088740126988374,118739383407718881207519232836477969228239525817098647533836599113002927962125597119991656816770859236,86502933391270195345585642043562659297034999141585807222427467557479670701860053372678412132361578292,58602302866913786144990079134886098534184368059910740955376623495119927334635816477436819129046037900,37618490091979748018260454204109940753226327432670596598127410540035424153116321816777756894347699525]
  w := [37219110401500939961842649189753063297053408376773296157509985295623830957682657223864777384405979412,7299030569915904478927159049200179728620645898649414505116605484483259988376397446309577069363360978,54116885883624670764604359305608530275329032544976598585805339426227670589796007361326704993306777025,23248120423514830841311375969255087792387966923835747099325608033148761357120739634425636183012553625,41866175533109942080674384991859131225955777658191923839932254069390774764311106824155555121322051220,64032683686928573552804870812178813786871492078081050553034805270201339053063095790166148373521836314,18823119443918064513576109315917422510155188147868242859488830017813172846849529452336950636534647823,3404401847492270440910254426382709230233553089596784496011460207718290873298990279335208713067202636,36868088794160525058917335484491338102546293584157992261250672219139155228517626989310305298746777681]
  left := 48658455573363133575156503801601676281944000975061987671449371154108253837828042840705669658161712671666047527504591715351915294438007
  right := 150900618221904868299999406653376411058864263809012512175414154736459251269261330537200435348654214880008267226294606734275086391968069
  other := 63407067874115627216421862393174096959741943804433246926515895897267900047405833808554343391338656406720474504374443788187934032160340
theorem forced4 : valid d4 = true := by decide +kernel
def d5 : Join where
  b := 10
  h := 8
  p := 39
  q := 54
  r := 10
  s := 1
  g := 50
  a := 5
  d := 39
  i := 8
  j := 4
  old := [115645990684657488719537007166251686593800244478892473979248275263185879933765269685304857467128131713,122173025115015019295965294467893219000588624376745181231002176961113867500757078527326776843865694272,49545586343718128369757701930426385715297069782313238215387059452380820972758112282950549546204202449,101646103099367587889400560170321425668553076037855342403623776842367808910956641589128354171091231815,44861892374241704997613669443216785827088195031357989728003121736166328485897203103640910618075623635,58012193809367856158914969892824078500308785393463095336364875809836721949839858999284528297828160706,97566569713823990687035084043433330620243934525561955228820640633628725867175781670897128110849208326,22994333237199598201618737302668623985554283354767009489059355254520144142392279454456025013519671641,112424171262366647154364371645595386926836502866150786986914274292648016309005008482949488574666375427,122173025115015019295965294467893219000588624376745181231002176961113867500757078527326776843865694272,104009457782258323235913764915985869330867930989133470029609394675744702927126788812225297270639182978,68469412442273420062576267196242793396892752655037258680597699355783885221772636383853128542611599553,94747791149968064460507451441639460501956251035981382899417334975325230778843837720899407483861205127,95035867913443634594602180481896820887371569949581893341857457545745728926587662903112171838201409878,80554698966177215343413075933175391395076811521662411781714642518640593712152134088797291139055563856,55425330221889145499499951346065556902578599622346106968554694239617504564396456562485668150555099538,119467628775197790903318580213957896099495146400749358753839259148287409678155782954140771442279912644,16808822011192493456001229784880061937460520276025048656149307304953424167461402211200233421629300800,99911784990340245141509037295045784182693285965177002449303518519167176688322470107501131225629466688,57849206572448026516087187471324518235493707593264470373290793154320317364130960618146524997364755840,51215800687458190751219584509789558158034428319114412571152742830111488597250782331906126024549343296,5516551887796161396634987316940475408655376853562323686031470752442605663412292923225572411674804288,115504747967360132850779245162315358707970666550949092022082238637460282973811166005167363757212442720,110783354788543731628918265117051550355200311885391794246760814909259984932751148999136680008747851840,80547688908236835174232452733063521716759715682173870694595745926344354068346922486592794269378267081,36131991419891831593039292034650496530929116755691460422138860222512493571524882270444999661408906373,58693561382202283774197648365566251323444973180431381364825891297243063056234274843570831355893326677,51746103018064536156015857451685590524835060705315669940188536234348143688834375930211444384685266094,87086965969755644427450222924799169885706827343562234538473173125172360933322153139913596440607886280,5531280834835285664123050124610838894101034173115627418639975635450329812914364678993376092912470453,18037117540849008578402427431858363744173085257547510461415089693190838481637982448971729300609947035,66211102207578070462121531402001204535643783747216891463195521223405499062305763247224549456017675794,82584130732833202713815410437327877435563625136744107597860964282617115395793618075394301449370442420,56064518459115594917105912810055953849557272313728756199786133325461607011884088076918322502073766684,43325295413057567543569992999079536097069889304051154883649620828034081162647654056458226066226276698,61876526258696168121282076450493447679429527838354388889271799300777318251093477577838737637534256553,104323120955122339918139899700621590869812631726363017416420596970501997185162554514025675778331002322,51973734306807312742979033414660144055452092058207694121392701930677208941849293232477454785658080150,5170515995379767833209643729457257580119970204491704834279831402848972059792108748177866718718075817,109605386819788134978753875066258004709564114986556963499945055383063927424277361402240765462822433331,62549844610886325613891835153302760916081005920031035361794436145178392717615191034093424826717125921,25648747123834395587300484745503601588232397816539188013577034961427754018483967806413004788488270878,64131133995111704644574721268325785641005114709575905125438897075195187668667914329830756321585927540,11648935301196258930508831526205012317782677289476327926572901002653932653985186683207481671711049674,774437461847728139384910456482648664611579796530143797207484645578078007608937214906580171359885380]
  u := [39889764797802429243524040520401106089375596907042001785197149197968997569554787302387942061992220971,70936781774026910777358142283552522681303866939852121956014969591844879343619642607078909254692909215,9856966610402300046185865809624420433109841521580034004114577337227733773237684454520116698273204812,33778110894403165038411488584493427773906488663693059187871222546058462944425872495474852915227237413,60033707643936746960524957869697087967503436130143187138960596393712651890106899764665845827520097514,29607818610582035311755818593901314215986519478350336717261799033001042008035029722729465422557513666,88080685422103611640958944308492318701540493393443282577521330171629916032323278506453160029121822752,13716254907741003220246626745870253923037023541913002490662951784449849966596761893877814702008570928,48124386008448570393288607977176244670338009872287809153303541570911756624821004042472663945860357529,61509393329215967417701525742533663355119068071047237523672154170710018928754827301301238225352059191]
  v := [69329364201284236602541176894830632775867108832552090815356831517409871030303037673372286880732753395,29758691348777942327034455825071419815612190284483891721302685335768706431094563630159678921494979566,105331654342761080361430730669491846178598789852722555282239113770205867979621636749873185806513785676,5352417303993024915935983057700344387471487001814527649087937231209814888203070484918729896614804591,121846883855565412899190101340023843979240671855088445185518794868630964048569059027370637871083684546,7698851970024108716014997471175377466295420856736348377085434174799074452058542790358463748535412210,3940962892310297155636944538731636716216576628677531029681044488585546809648949893292658758405545264,56329434041770231158367180219194864984799576389021309083298270654744865421017865774343670000330414246,36453565724156162900207222555609630795144463617739138413275579896941965288621622958301883207786046835,64916472404491307526235455925242768938233843645926737885205596293212577608639917628508911090323706019]
  w := [3180068109726578290811532807186167398718802952616027536573927093346000065276608806568448449405849004,40148441249798504712092762345121913460339467263088758591848846520463114381118844992137966645127955433,21008505326763806466142512378649624887333259015992676626523173552050867530106055853951594650155700697,119403914054833530653136697371023560062801499076784909164824189936012372394531345108995339669544519503,100621581180360337874030130343506853607957854721440841626394944776783992520369560102817432998986990699,37903530279270893141808435747141000601577094271250224977502887557293254220243566696692466876769807258,37505544601636298113835149804176409724286050941712109704467910362667652775032512556898308852394338916,62491599241842549990394239738147119402644105527566308559566776766840351471646230060269451409351252458,67944485147870696015838184230399051277739720596932826769173134397982809581718574217192693405405867142,64938830072711414209764347530814168253070003357890420144400721785799264335694049944263839898450949380]
  left := 15000148878352963609494712844984741177936302008602057739396656048373897548523624472032392922048914291624109776399853137907920556689552
  right := 190655137924635230799085521442777335788875038268064207933801614885990848580432686002045465869692345617618812366975603191340828607381577
  other := 577073931803845912376800318905855283884002447861152251162988101472997328463792228139078708375852692736432927954911878005404220195849
theorem forced5 : valid d5 = true := by decide +kernel
def d6 : Join where
  b := 9
  h := 8
  p := 52
  q := 53
  r := 33
  s := 42
  g := 19
  a := 41
  d := 52
  i := 4
  j := 2
  old := [115645990684657488719537007166251686593800244478892473979248275263185879933765269685304857467128131713,122173025115015019295965294467893219000588624376745181231002176961113867500757078527326776843865694272,55897485339036643573210283484198534612787717930853912761798548815822406260200317531624595767105511447,56039575785695471073233276907336174822266407181290524831142605598535842647814661197104542013876867349,95477316072449876007371029041790667071849027864650172482752745283309490805099736191829758595203360067,121992883961504024448823618106511141730315797109059532537647265568081850787658015724122217300620215750,80534635011887273211276236024328578139199610651180733476360686088399182398869212073594602793986244935,78257571874075976214117577311630231465437214851099344761250450844242107215483656862120756191564427458,122173025115015019295965294467893219000588624376745181231002176961113867500757078527326776843865694272,115391063378799975201896959910710539309244327894945284299191914885937598653905807998898993471918453058,58050615768669256157118147024330384744193923616109070057637230546063614785267476795008095949705183428,102411780313019793810206173470276226370559866733758134921535438756095398555592396243404319980118962580,60616880462740268062925166297773671276726972067947096877219772745883498000130855350906074129952687425,117477942015570988032520972940705252758016003025584932078008618053222949855411242626582147481996652694,62461831102741436638626054924919703583144501810339086691493882183628046848436981119862899996841301447,64744259954539670233253277752535923177375149592306215052887621761631486339605905771909787769285386304,104391931817634123311131301452678344632452261202970130971946734204796562482211235082241273057499684928,108391519902766262108332438634396356293055112584095489390016548652869483221419855714244000641134108736,112729259161281365080052740995007129675291078803756024584275756092124352929081512493880385303212728384,57988689486077976431511146030003918025743619467097825369504540362426977397056456334257592308861771840,92951002703696056918248292390607665664786819532332657044359459487563378098250802522781522943495905344,50430702622365531525060102327505747185034092292076446693466476680416087761064718864187397620592618095,18700177381472840950883581203015943917047301799559083303357857217673802290208755480511562993504573264,115484826633192304975421243674770693342621633971086383021867391507679279510670570675114864041858306851,118327599272018239573768382504568648862157163473401280645085032802057891785216389059137374150149167887,118841914517267134480330273650139087078107334602365302180806547874609186227903053811484227511122324441,105764692246610725629306115604298058338461574285350466831270926514683114529522346610878271657751987082,87495105496023326451207622806086006993769363421595773704803393666392555691450087232012747477283104397,86524714501850579875049783212513169653874490376405723870021040924714302849964833385405096409779008738,24764467534431223574158636499798965695177520374015685743793438489850507221170730000872149439090745885,18142983972979776431964684942294309670450317548306097257550901376943514183168262538658053851355650527,73414576990981715538705113084543963970049758759106142085074072513417317845914764441841092845256101136,40137085182676434296641410657414930407814754537376503998090600316002239070753643831117523679187442446,30949003092974971248084348990814663285038877342986540016031337333565194389083816205489376807218437555,117164374925948157484093731374883511547354565109878360183974339744881862528680400403500623382396568424,57230311271750721280984603098497656499963076636039597932346742485049065516846723964810023376233811345]
  u := [113025388849487294268894044878887545790608423506685477860398057847519634699383558565421252917710990318,23585106493369883500380559493849119582258086600631737264209803711624654653308735425227265154067683563,66389522827220703033911178188392320961765762689004778074856547917842438591098426069292296737633128999,36655367467753535190352874471737415354442500596779193986630623230955955624990500175840751587355555690,38638190493656283196221559241905044014561445077018659986636696757191820790933630720153360468021532451,121192347957916555716779766123182947243277456996140425503483724586308079511533552339373256065030755408,98476634908108842866543779200781300479344096742511991235638905430737365996007831056200153365313815798,107204664727000772675874449388410171607149289844289708420624261079963326476388614280309584889806161163,13971150980291823194121530103199704066523757696822300451082865312187138404699177291555712701483866018]
  v := [98066274187623065744558973076309050110546038685893851192004837826504660759097912817663987464976304161,104043738632529950657322713320697500259414178110318510030344734053969952356989195905985776050116714633,85803281211716060274230946174406336404555876394853956316486906948091142478184218156005752744206519671,64223840885615259556500790127052923475450996898907694342164590379399073599099513707129526476603873285,44024104527818699229797482384013729184621381444870645346073535394621576318829125680825433513768536022,83276284033059139798807227005596315568070356351124479109613710310575455720154246890324358541925795746,4045985636367766262740966295529389977028789836881650920749124340654778644158288073756511015793437733,56120854895026907226066845659173827349927470532970346088524639149191436576879929669005487189731668648,107434077219436863668465924067844772244102676694718953590096922538161172412192710224381443189445933017]
  w := [29448012475653611026065773465879031883785387347361596631456055275336709129620359970652716799804142623,12508675226633156697942481360069260986549940168714984833091314701243962179273583090950072476766384374,104082750146185430449369493081391178872127928582694153155957815935771072078999036029260111585378987264,5203930525543375799712997532793160769161206144174020804029210991936732887120715803262831390802243892,48517746802129411834876081958168451787614423702400362415862452725043456303285768060162349173670007388,35852662089609137076682443321519340618888587346491076993520319013913414489223187817468797661123037727,24652008725051904978841353000009099229904918130359846834906019196799219606802393573820134974818315060,55586213528125627724048673926556280137539396412001148238394270319864858018851794242418454693662316612,110030172029141323820985598734046250732312305300339864216943685469542372947409242944996263946515978058]
  left := 184783460155049124414545994284153964907790887112500793304492846377245232376535860298186877129275277078203133613885990184922971895977476
  right := 151410829440007443802494143327283036568730000365039081472693108614507949255183595593185484519074899868244879991255910723260053404534376
  other := 12089749735294493999632403589166919119202108473757293334118874081753238970492672243708520159053995408530354480230477626162106251875399
theorem forced6 : valid d6 = true := by decide +kernel
def d7 : Join where
  b := 10
  h := 4
  p := 53
  q := 55
  r := 19
  s := 43
  g := 28
  a := 44
  d := 53
  i := 5
  j := 3
  old := [115645990684657488719537007166251686593800244478892473979248275263185879933765269685304857467128131713,122173025115015019295965294467893219000588624376745181231002176961113867500757078527326776843865694272,100254499294932445415378386196010470695445136890244919623311106442762948788303115581809020479426626137,91508056137143889294449002741998605930072234910953221603935982064183063204017388605175181049154086471,3646436596011294208594505748976870268281017788064426434726663007964953533854723758730969858013950171,63077103189075317902218668979908959555508593214685028627683094045020627934690014944181538103353415362,119910386320775442794817904786024479844537566716371066032216721204066094090886717724652108662362775558,95029308682968691707852361310316672534824508169298678410654511420618899053256333575140076724055728477,91243288021263369254518244852740648374023959750202669648276332576251604539648322741249237853019046147,122173025115015019295965294467893219000588624376745181231002176961113867500757078527326776843865694272,73163701720436529008116746517557609561245492174991051423452557143703646572581677677215156739021751938,14716128639505195764736345638209030013858093234427472073094567011867231062348969975338634310685323457,68995866509906658463940071718877504232432730215333192868588015059476695283447711042395995974651609223,93284192322682050373731603850668833306838342238671369296947154554803206950183749576179149529546240371,77219002458606243193653384043982363364903304802303713925224831228583284582689794592498847935553451608,17514838795705457355163902474543343112588034721243509620704554155369398291217258228322967333574709658,84158253569136649786404132287957534360454930423526486277727221509829061589338102984397961004436526788,106617706046151249945082340548636337870007995112842321961503580867577578727368785593072807796324180032,71003293748666218911202325494408660920527997893282638804247879013946855137090507285562192928942334016,65673471667976474487452758771267469028237970539654305460617323454665934825100905371853982897177110848,101894807141672600589031965277983393483203181037593187488248549585911138612326597464534269396851105856,82457572982094652873721293376824847848592810747667318688768425828602845937105126239439700090667536448,119463392048272466530952514178221252939114433497190974716079244509680161063228661197461264811245707380,65055486746364709180202847089771118231098269232415320674771997970803220747496887079443850219718713408,11642750994287785671271998382734801175805121315525520803682116038403253625522984958167500541023292776,7597918146605104960198486875757015156113321474274428977019541540396426442277730654644116842647698611,1312846317314930993746897894592909490511478889691818894104273315897113298133485266675118682644780587,119186125495821144187587201935250490796548752313382758949620340182836053696292953134611223772601408460,28662880604968533369196316695985524997102553839015981528402862419233247898863370236999340487736034226,17538308439951838010335501564123189813892651776084922729957374264480637230769687972551799387196103573,83949477090032818453180012170445759981586866285669209098518985650251663112872693197968276707523825996,81701360766941202360528590717909000401805752701781634498139924962996489145995793850068615291614530969,95719808900885382387788399708460679632069121200567609930878486965081460246788060817254490483683326151,79394306431527407479746555375145524071315888185716024313512053058414460115139636000813506945842362274,59492256655277900531366633818494167512934012344842447262939623193070809519867938896049273318067827946,107644319679572932861660949440732494064078780154715496764834744890516169770606580815597567064142103119,52679609091737008977109231611715091840920063907671771607780262761481544922831079917336209772345946334,29377493686417262892774079571701097908299994722847280721422126260073607430146491007785155605933749677,82575560233214206652190500619071999969583463938490731737193547697850605455300098929350360215484758475,18100941759452651464528847643476516486339219492783539134636952805056903194209574017204246997964507279,101065614310536529188224971939827552010985919413452800886843008500230238161654695482087941562367584032,93600612519734122754930208895284226799658485976203924982036166388053266484166074343729591320262273128,117310269994732869240232090076413475181704594112038160653509192249649226466220185594932432116386999024,61802417067660717016908079399591323488047633826833846803939140102281913925528878540701769273306111251,40640664525497849247010403573894048769273266592658690054850424641018850250455698511694261781351245057]
  u := [117545692112262741753556254223532931243005589351490237506521249107116851973677996607011125983126296920,12617911810659504583445298941216079346093927748141679586131715874833409398655554247513370241445802058,37274918438902236543410466250793226246130318606662864408755507142488770810836260567924100461980841383,87984107818911743065830023265351607172041290479824348973365064537096737682496838783329696039743191210,49822103571508753483672999357914429944350382802275339323065932412998360078382847592304877509031871956,94164727849317616367295296980428766321568574067883329972227409874397954238641029113372328213781843034,105314549116417836483738855820206969572601217400412594756377334865145605007503807302021830213181768427,109732977751140893610977699742458521123194371960540803428109937471750897521681607576603772197122007074,24121740993462648550735980171554275380820375930859293119077598899094184475365435818677278915167086815,7933868750607287293924444688448647768187143176826032504198140211591020283786681084693211243269875016]
  v := [46069751614384463766304532726859998266129147300927498445060828954369315245234918990343902279989090721,119128344868177595382665567583074906018798058999456104613786559036989646459599993501095622424154616340,40760683136698095123149661069764917374093951270595124128611264028003913395995196258573505516936721280,116805590428061075022276347340561778103451441318328454542756777209284622712505964370472114017123817866,66451730819346545841388015775520630711712510348144696882080826355634998923541838646795445685386221669,101149362656683296274838369145559035288374254312810291814624463933488257850795356802264843420388645913,32452920368811544791770867601631018867534965988828662470597495603695415792647419084475546074783828724,71489442978342483253243753312119616781153490292296319197259936255176784397359826240443447572973916206,36683702007430513133874101356362735575864514158857863897088660552632754275333417084149948514288481636,101660229500190329453794963086209622498138151369023065600728487013484978716418353142375934569451439145]
  w := [39875702935005886199300171707332638781161863381932639482513379140053575507986982079316393544708281185,86706049875935220621138062447184434598798426322832852808986043189278704816540574216235343879344335389,100826437380894645913024482508624692369521371597119922916233533722799506252019111609247642907417922229,116351814834692632772377366562030883785177701342112209452055778809022037419955020413291024792029240013,77100899394011694030505748809941261682286793174991984124541770762103932093994436216375647298977183406,36133787264751769453985575492002784602078720469632795106244539499828294745466394162093032443366876679,24828506390649200095507228212340642684853199267135697764326525323374187855521722863027513869281338564,16132303751453166309388435538379306504779509913944890829314471948065384757229656163619135446289515171,121257974707972398437346425398116340710769080460336852896756809390621118536526703038668021203655662936,98099552630841396993634589425492267901037397180880317157261562821059819251598985060052670050518534149]
  left := 116420339268787448561386330091907741782242701423667377597602603082493396237772182542699486982946602511091790625962574757166294368466745
  right := 3020363421498107945744798624124587636704420376220714960729731911358388147369107250022636394758593689195262503781047517446784827797575
  other := 322494783358506779306280213512303125352496943327635629926034233233857504823991803767120842137381346687423469032245332157322986299471873
theorem forced7 : valid d7 = true := by decide +kernel
def d8 : Join where
  b := 9
  h := 3
  p := 4
  q := 16
  r := 37
  s := 5
  g := 41
  a := 4
  d := 13
  i := 4
  j := 3
  old := [115645990684657488719537007166251686593800244478892473979248275263185879933765269685304857467128131713,122173025115015019295965294467893219000588624376745181231002176961113867500757078527326776843865694272,73598992629245040750810197578079656164168029390384864813184919690290435563208635176662678731872125151,104059160294524770470624045480781590017754629895778638612698159032275965074211827891568726901204738077,101837292496349679143174158127294305811287317690568411524351598439468774098250586928875416576005248838,117250081980559273644090464497774736367739084649145203911267473973429659547428989590966982713288193986,119231754777870946146017311777373549138856012588192614325131526828379489471106574658610755753153519879,84369667922392726245707897316089654204555896686246091634339374760430596670813505521292849444738826563,122173025115015019295965294467893219000588624376745181231002176961113867500757078527326776843865694272,104050140751438582172545459812758633499077393771539946995972869174236711586720244102465489673374941313,110552071339098248418195204602053043047338945312213844220898145886778177135683338792369317225450189214,95380279820534153418332327173533175335400480716505846793710901681126295009856587258777807356006363356,91031875482889668014299738937774460388257406401211025430928874885323892408402855417902851220386611527,91409970598193191153285328874075835778818010063529923317940617528245765850537986060710843842119628612,78386190148058030516587411593574494599645501553083851009790007283586508300850653560531551402002339778,86459763306257948159800664497068229093389275523248513266344253229038930722599764834043323519861530688,106543371774250167002143854054342822261155867109736566447675005419953273105753095880216739830639108160,113008553666349743300813391585190867919344085962176657774771130252452246604758960013715947474610036800,89016464696929344917856720977131455406676470857045307493147194307269419695175918607290235848403722304,103956123706879875348394648328870612237537353516360423153570187342466648440060726951665758081360076864,117689569516466692399154395183600794739713603953298205966442809657736757267809668783470983624186929216,8841210098648278748466539530968104964091045646905007675563170019594850684629792960959822026707493620,24754695142638952276474566742647459108333865982121677136463225147735562421268990352498025917630907478,50619860495629479128035597714857115800956166705382387575061000420737148287756236755277012099529848398,13489937309744965606477868269765060664361593334665958697934475661298815998881996810730129488739354160,44419901459843876640615969781559669156054521385781799443086953517971076075291340308053198371211798966,118809820898745944845767231271833269362679564161752086907034731109789854799295143260749634437584036387,25210043381234211966929120442807158682289533759411638396476371418424254230805706353329744945368057110,72291539458970992501989725237707251110513731162181209658279386963613060373923320606122899907953442958,39410882121651483894446221480628547490929145737867180149469518902121589602366438296171023579639621784,68097578242772474615256805805049280535590388882243866731540510817180577610543722263385258431445406310,54168826542083143195227214731087306644005896614688653164515460358851841674730111891947739527562877238,108051439090877694756981477433724023282648883004517487166955575779168988982448555129336035089285416074,90485836296423817722756861827297748518381806602819932128098573963014139183716131570705148141593376533,106575754218138194763560783423288551162177649327507222348987799060818387274715702029887459069112728035,97076652044463598556931081419983236855925671914426491806504759516735184636951600966965111143666330953]
  u := [52005703271015596820502522719956065565249719394928040939422340717906011766493900575542521388153306245,59332793900905859584743747749073240437719435408514414581980799782913201291199447387858796677553373504,897958840064585890278854907951422048115323580109599458147462864979569819700009761310512985020922100,20076428876903842760142753402596046162486241312258612373700147471889384616852484254643597384576226339,121673525119819482915746295042313949030833299185653456625422367405542048714119998374098960637696847092,12726796289079899892697674695926211139448600235663339713587843584778041734853382566412025849083527326,42127125235840353953197930169735379059471545591084824006055532944372090395994061794134836649789605962,71211278296698033998772329287473263663102897569285335946668476382453398717586073965399114641649574150,64874543502492124809513650262199960746234931625520227589832636502855847313837787148887418435534762001]
  v := [75426312285704557175684504750814104001416742443258218335333840000770981657287642841541036387810209956,85666884277287053651247554273393129589408126609662666185861248365678245575399474629388331970040003280,62544509864844861310543858948876853616903490479198030381033040148366117864513606695639698614154206635,40929312610424553710215151491013450973825866154878520497028978690541602316859380436650884227762538634,84018697355873089927300621420309761004126985298759979658241888842488220725627713957074589810183816115,4533501139914875148331603425620841507360140321223800647011679943182162048219494231416995902316299742,25441085001442923631707114070411302782993986338919376282061192390953621054273036471076988003428082531,19165350586005211194358814847935877319998987127637866003086393682566720620103120097767493640890687552,72937125801594200978085251674925557873336339686417178950776790319114340823557281362690266799380995504]
  w := [19029592411482645429092182906285682760965283503151685441570843937303280561576417895605617495421336973,83258320343946433957186185678691812749869537271237275507404296218328408645574321598893256868462876140,37885303727742250926034237660401286988685794013144937346701581830134760079777781381666795206482789365,44737293896125295084477199811534899848765989629947563574487604524938006157454906602304481311338673840,8862667305420817749539239969170395729508246985244965410558197989141631570506088278239279549104862604,80932360979330030032379156114413735684435393059000228447999962331492119052385058092622672672009585953,63614851436447292975154613098031539687599368860455572922033873998681420132971388534654590106295268033,88781951498263050960371554698516885744325509789480423467697230295515482114284662009952734401249892125,25546940989179014668822265750221169666576744248344268061783103160414243487392891706353010430849379786]
  left := 292805975329565765231348300934142487839841978336308298819998819520377015475462084566349425804514427086404553300426631830581574135996451
  right := 17817225229386166557244594531550160521214173699558700966440254543663093226066053215172316305378990895698593694228408287244005073516098
  other := 54513767586729479179737177891469448795826087887329184094331997191231852097455467409472001626668285493181859190209151724219793945925416
theorem forced8 : valid d8 = true := by decide +kernel
def d9 : Join where
  b := 10
  h := 0
  p := 4
  q := 46
  r := 9
  s := 22
  g := 43
  a := 4
  d := 33
  i := 8
  j := 1
  old := [115645990684657488719537007166251686593800244478892473979248275263185879933765269685304857467128131713,122173025115015019295965294467893219000588624376745181231002176961113867500757078527326776843865694272,34692247328626486357500225186416623078345175940115191425331969761995384608773605260195641033552431585,110919489002854564986462342394885110862571276608970155981222953905015646895874173360992182781579241543,91170782184452827578688608478874160659112530789348678295599930960620936916745263377847028708503220451,88779912056933722081022124279555734132112053098781444818638123372909506285195573906541840961786616002,42871214902735562469990223858229747747613269843617435035692378328413000738972930383461515889002094598,58673992687713712827557677459470571687160443058559108611634315069491234514857843152376334841718792566,102144899915505465416265058122996537463490892119293070939751740622544715627384929517944020634165051651,122173025115015019295965294467893219000588624376745181231002176961113867500757078527326776843865694272,84921886677891161088202094723627901037100347181099636970042717854742890029616927131042266677352876802,78351634737602931680394889954401816442540156681255943225730820146030872758731324411769639010053681345,93463640943280150762802920697688771803522707429775082948331767291317480535891147629037188324169613447,115507008358100326131299362458161078580406065333322870137472050569074070511392178432001778320010654071,121852071099126490263311347211094874017647791158370853859916851799515851234566423601542713075329284192,36696113398527882897564592704569743988102426047111108438782402214527932932413778130944658610670903714,99712470098103908059262731778175876908102635626901556525546187256369356039933869425453365232134396100,88674362825522451915186965511444628638067147419961340144960066051126589202951073139185294679495942208,84694871538643688496934705136677380010004510265625401151057181265656925292662445183516324323874578496,102386260976670319631060906847186170464754505837097908657963689492177650752952213141744865540028771136,93393227296794821833616495201728549078486599927111739307003292376284107955486343863363011240702779456,59490466248635631236243627639734008331383899827952135939647908586788628701167907898549956251814408256,1371667651776468227773150140641429368597942418943892599809446199611060205478237460814963189598658672,80235604875379130309004585503727974048240732008420246418384501698069110758396341835656405621091868736,70343403472667057542823170156774146636721471745529108033984152095730474624976580174359839172096725743,88406011195209272992645431810899810849434349825068629265811182740303617056377976071177007445209420318,57935582822646521725080098729500637302117026641906248838302387890539854087602097824999501916007612587,737906711282139014205112227064052884558648657639180664491137440129807855896917638540896871934458035,82037289459089492873580046008046384307137631958874307929291000242834248155234999731766041560289498391,47405996819956009496909296004312401199966036894616462766109673626708995880850486852396471017498114467,60144941620222587921639567467836993194986825198387872142413348175631981164284432764807739668365347147,49891048986327864706042608136981920667856886819641342463525569344412789948773850446386144539337245965,65147396163052128040076004576710682047927314691870738641860267503044952238770959256641612318982845993,113037705136500575231535091216583141382649687091851802316716512882059633552865459965390100467594682567,33719233741210398780726519579981648643533815320596310198843428263957458559256461024365336247976948304,83806779393295275239496998064108567911368610005710413550419974193440963615267269814504428986777555236,31690616589598268901277717323875712366723151244147144610260926490636449678947154132984393727279015707,61670121045828077257347849441596633158051952735401515304830829183758582468527521298154016811160997036,38484705913490354932096846212091430967564903441804107331622947778053656697394008559767797125435395151,107509790497626301983256130951629792863193701945309513666642326601324229646740586664705811681916564020,57263715228186404455197935395886132431702371563001099209609561669112953245367849484071969268902083984,91243159440928380979309093067640707525264137760920637950240818481313689907861288489518215381617545582,84158999552892324647614349275174493206552322113356711494782029958084261853587631848691248135899855700,73904970652558201265735927442174658625253535146943376562851267913671846558537331347761478359318030708,44182109929365323194559516456246728041707934904208477083046542801817942910885240660281071490326378951]
  u := [55958625230777381993700379525750175658686066645602784678016217285971067916991085948227181512300994030,39023657352505623338098391105259542614572993373817935674469712870372082841851602739343540907303766064,66527889117558050521668746800909666854813707224044502023933489730868339960353081890705446430432188149,2810426795715193973612649094302016764959601773064335899074092700813460418688475385832140990742673582,66994788465422221933258750711424176835171333158987192166300427828779642249956457613740145199549412881,491200326590312443818908379617648470867335339135934137035228488014367881973600461866359003777258141,58686615513231687974080536742395674720322105878611878346541698075800379740306977341453270238392760485,6808793880419937459908016432266691170375759578427733413665056879223936265627642813154196575323282548,99931830725196184939562379660753193711958921417571628288206306403195719624198040218645685789496261056,88247434264356811573131008831975611826242309645021703509491454158988567303041991312767808610466748057]
  v := [21438020168244743622542134359963852955522472634551538920304018937318386953679112054815460166175221743,75197999837907451772110841736000744936881872582158076572208834859533473897777630351140996205347754961,37417541758076963028561397021941117307533541282662966892374970441920323271764504682103567100934750583,41194472086969768129588365320704966694092001632533597067341090070524133574867205960649938669300386935,111003799015920400865599851600144260492453708416712982243964999915927299289072210167492247729077171295,114202218948682613481640113175919458173450815769164925189321562422607023776027772790609886046570678343,45149965583484547817275281728180223818119469863196849037881351368945036774416037303983320614131257482,25505932432886813707360513960728054714698205780713604562697535314801352867325071613654087250869299229,78800329691960658562412929343267276785330856208872201740904987695515266475147541555172695775523646510,18368869450806839688434982711142367582225008517676680528887246635028965511417843859742550500820319122]
  w := [60228337392222532039187856052765315381951972569315733753282617002864743403562437779150473739820988970,41831943650512593714448700849413357717390704248174335243104829548835731008012074899816905897391221536,15898869132837501704179301467330172124793961800255674302201252369872709441084497148439375957294528460,37408468713129522757970406468981398466428480020734220661814576089105160131854114653028526115131388532,8090975291666082821019832443180339655285257347634416123654718888529414897272037446249187895526639091,47070856834673275507947218045871099201827406630320428328951457208519479838210615730737490194319417473,1201705507376315435745252045698440475397694342328892909733440553714608071159257393459752946004556691,79172762874758285766426436866378992784866403505015884199684742336327147469736346525214479796952441510,119939632084166269452713253347335570874836107761634440557460456321770033137605838744203349255353866957,30813839410636549326384584170173803992926253413597887924450560610506074828274420853339888705715657430]
  left := 369165875284992266713550600096618733508443732718408612366332404122726895600166495417440111659233165657547835825887617348073543358833237
  right := 71005483747895327639538684647941521627272854493758691962140358557965027432748849235651249875416170640899724131553958660836853246529814
  other := 233739050945601710327354988898236497824748342030056521139138028486475523144214864678267779675314986647004308230472500339681980998486066
theorem forced9 : valid d9 = true := by decide +kernel
def d10 : Join where
  b := 10
  h := 5
  p := 26
  q := 29
  r := 46
  s := 26
  g := 19
  a := 15
  d := 26
  i := 6
  j := 1
  old := [115645990684657488719537007166251686593800244478892473979248275263185879933765269685304857467128131713,122173025115015019295965294467893219000588624376745181231002176961113867500757078527326776843865694272,98029883778044398366859109188142590214425945098555307542331647167065129359409402722375969277146720618,116391591082357105867696700491210258516249506326889992398728978119810923492256348688562988628038011207,119641822187851791486441993955826845821748517913160466336468341153063046182115468292973466718301090021,100298381859905405730880455436570310179214969871229103872726430554435417516615782164541585253110913474,117693581955095023058373764445572038118746018472702743005810914552752857921052365043029981013406396422,104510998793089871142703652364196739604745331429931945541126801069285229829380044145831558966518243687,106860625685108029924689376275054999180435900473519084350150549018170298229066622273827269895844790531,122173025115015019295965294467893219000588624376745181231002176961113867500757078527326776843865694272,95683054659476478605503436112632188824981736986214592052849294887338445666947498621438616792796774850,66362320743988502364348935232854683459131884569706253000273461612624571196070366663882846434372645057,102112901673618314735704544521859230866616011518617137163022244284932672735725897984453487511777837191,95721395789164710786020192468538901943145525048473153248149691208827837187960594600869214074476441958,78128028359562289958815424787944837185090087624888773829353357396077653523868789287857514432851237366,113746789476042438630538020748298034977009319672172625555534012363488733119319091100427437387508310436,111201993891066616246439101098767334629059432156661263454731981997196673298883808500229028230369540420,93235698773261644388213488987450374825250420752911279125703329213541455399959929001618892260058604992,46132361193459978497328636431699079742465950705509365882040214816258700463407243347467050402120998976,91340518068473048948501785570192379023803581763245652902112555987939565595110898023863486745114583104,112939178045104907155824140953951354786148312498332839409303993839507562807113796469921676743655825472,115183198518360013502792810096643280970716893182788972239328275049581701039916754517394224980736090176,99925621496164009192617217909807811321427934131164111931471155137458281945848850944938813454403170402,91070409169673732018831330609302722030444969051215591158762615729830851483749420475651693804272754752,43302425761735925959128295511567538557534765555623768077521461643497852481518015653592075474523728999,38837121807372126527826980047796013807393571115606288933746804861298970958585932801062295563256506053,83258692752722588290479100746881293929683647295744187556110186458627772966240637907704168316464195615,47697034433927313953519850059348798487365900302017594761033078086070468788571711479368550640621125705,63105479703116666919251649256051323113018907250264507342939620773820522567324422855310906515080697320,14296314859423011792515658724581121400425115555391026253167478063904212656550594039353647779280812115,9107336394417160965796767664827386445346704796051767137796085418285275726065260262872862466706037940,31221059158812742896792163167747199463204231225907396713429723411091211546344939236259783255602802067,58111761515604103404008427689310359217691605412879856725029355793615515903483353447024337174224927901,7919216199232824632380364719517033352389635171280574347387425105069891792230908505057624859326428005,39518595141779844299019440927324680797957709221464905622097111485614310284783532929683983153853495472,62646539009514931580591921636746545609403589585931215426017706360986334440278414149823073984491381601,100766801562120102193342807872411512513460022507457133898877467730733590498885171173584810569001371569,49042923722609176420678050097384241330201602427423570217743895591928086828282031470241719120713256436,76753716352275016935833847168766112508575194787786733247780465610902884439177636464448015624934400238,23103081307611619432747635873069606656032853689585220347539846177614302151037021183175564849566772099,114303110402900869263243026158092436734766747645460210616598780393279896285110913377780123686594099159,84796317310049497292626716132437011716551452890723702266512701850026814808412226299603245950997455906,61672367265865824289578696581886231886763068463675807015811806937903415617275052128132289397459334545,114562209148024434067512152475718884160307272165931538280309541874321243790991493356051400692844947344,31689225201158034871086356315792583215424858434540713247111259515303453263922968760815665516722410144]
  u := [61451079877547170765857378505809840964253707366484391576807035426127945009249120267776456308945441012,45607659940342880293068091100148859085318257978957920230733625498722344083646989874194715495803283779,71338867475759919276000445699710547833188192764849887662451628266213580501833822718660507622963450530,104706740113561844796072985091570152989269299744938573476158238014844650008957863634771841475808887146,24106109056541323247556014558701418031486009742432347510389023657284235416040743492985241281236997696,16534403237219714050617365686809978666500753603874591943288677747084067694958714455669611977451711258,91301934750381155222112743371383563131852231623093649648347401235353063232093785281346463804728863264,50854576730183304747440921140600711075335848617179088013974121382430303919878656252165368555865962536,65021083035532744210496778321087820059172937898098826364523015377142177295791141813917345956757639687,111267624391997300996674956987279656664976913252009382556827543488415172879089811616967983883258246634]
  v := [18676671429432209160513338994815922661037876931958796178722044303548678629055438084750391776748510531,72412652054271069063696513033854382773614068325887709512172216784545974010516055067191124557433005461,5051511251774259504077662492492540312362158500870480102879682692405910251231668122638980707502068614,32215697251508064931155733281794679123052673296555999751475835530011930528080729948075953722335276372,103213923334808190556126302805004395594882737557019574871919271890075301502468710923208572959553541846,58399592896232483143578838988248298364991905881152672565667811191707166110901028140770748782568030757,43924476695181942552537266941107489083749626272718980993896728449242134587294923573484616629854263412,102829150261052623724766090313548769535804127237818168393940895759302196754385863550825510175605396511,56169129927248521306663676127722420212388590860798696066148258788150820933923154526359939311784311808,110606568734024159974389044004478387541545065075580672092812833052743439791203564933646256809342991425]
  w := [68324669791992423241465150412179290357634949354684594553765000988287573849545130012868797443564503504,16454966681462016427215215975419983815688156980519430155458936331455113080248273668630219385881455578,81082827391063181727889942196635751322815289201773620070126749414492999775192129763818261686298652010,75608793365887416688179185306148741435563464651854365372541551652775335745926723919485037985461261843,48228841964654579658726440140114925603321142114061449037569910361896267845474092702003925435566994793,110425842994457121765994114156500343120340395956175467932132568283714507632534153671963152965014132062,25745731134976251399626575803630014517069003809192216880730622079059104093863595067830826933096833228,88290924734856985573315791372406763807606227515948449332036586258135064860128624868605677402753543508,114583786460414938808966105520336013068894340170555900574469131590380774477517744386203627730569335202,36852339901969750576007983348825044731294957648043823939601373739169700836251591865164895837679145522]
  left := 48700914939843742463727620632701414485984594761914767121547966279912842894327937508935964983660794015318375281015455318961770832936983
  right := 424296413570795536387878034384090769654785393693184069964714168631943769163541160336264122739219411901204532702651552485916757506364198
  other := 230165645468810649069793469807816322031506275240167901910239979287183768651233970183435917483886589749315985149925074127477966988379432
theorem forced10 : valid d10 = true := by decide +kernel
def d11 : Join where
  b := 10
  h := 2
  p := 42
  q := 45
  r := 49
  s := 44
  g := 38
  a := 42
  d := 43
  i := 4
  j := 2
  old := [115645990684657488719537007166251686593800244478892473979248275263185879933765269685304857467128131713,122173025115015019295965294467893219000588624376745181231002176961113867500757078527326776843865694272,101950208741343922293219508542778445240954546426190513741886569401469837186727991137662067710308288617,98024100463454111646912061361460829531683397748871619192862465830202636827020211083669331130553379399,96302483867915658701657897127718573186108604586045262290521043096704924400239315353596736213661282539,122172449251119779949081801986387012952356559830776601575575854452256716050114991220335446443496315586,4769496912833082655249581917788654463263007078522583524686715826169485090778102661948138021324283910,19287969939419658631013417163304286246045991011208200808685485912680436312387238949976038973680673091,113182072023258374623611416034995813710058877470689894967908210015625381731258776400334522830420181251,122173025115015019295965294467893219000588624376745181231002176961113867500757078527326776843865694272,108966147920520424682144341677445868993698653057031196932140932538223976706098606262455399118176011714,67355044886279593999882655435627955243766393792011968849988630105862520502957432525158220116213919937,113456554419868145705295581555463285775580057980504750664178753683700429831261535072378423477987704967,113151625723491008716965487618825552190065054669449083087460650143020870983669605908650824652995178857,27189012710904015329227471498149708773834566340392207507510829680285805792087945748802004722021743208,104481119695504427731520346343093051025625936290144632031170068139496514286223579323579643635076350378,89225390920833793094424559444028745349096461682639381503452364408558202952416994918186229674516323012,119832891206310521491885083705740099741018679923598145836808275193174653873601494012789573243275845696,102987329934034239460548159763303876273639790045581044505061847354059742062160096081597948206347198528,111168385757013767713334312790702299044950328417004591144114846165304675964014149428992222020391152704,102178558924279719703443629047330576196250375345486559835523851401748235392478056039014772984322465856,112513556969722296171364997717701621614171908487304228578653312841148612422583804970245955600623030336,96536904371006776918839891367494869620308803711869452013278121184193846830999225385386843207069343808,102144941244899530298141246524588662193944983913648063693422856656384760748965551278808351343282757696,61750370836345715920452596264159815951957865937196548674439149777531380480084540472335844100289517806,116658312348582741778574289059917871525697789648346725672979980558893125757574049203000577777072413730,92152246435424050500718330327806186854486525301517752063468011745314345849849669050446054092764484848,48772499613179222058725275083628549496127223247368683617247062936067978332984469505130661357881698969,101631150930506500719876667511833266096556600418734942809886715094054860894771182220138889365848142125,30055607909055693729646222768775672635950770499321981312687981354175413495664857873970951142956921768,17713091604462356566314680568412907251346574464777139033613863345250281906053043430073647922496566035,70627189840334560274973717017823360954105175311758796249386758248080197621680041511696496929087607696,121324967914260962725591279922623044029083066617600950014773328746898818595647357683712319488968837317,3542238198265713009605380708070983348844586346606308951705447724072561018380477743908006961895834082,99427718635325821447079488911869760778339825200294493910901599437482096907872300908158927083333037174,82003567783596949288348715173974801515210508395120047160726728065616842160391171781741285699930704083,16874544669382601829797250264273473791860685421339503307726323084890099791116206436244808934937669743,60582111604265810973167413493065264978429848303396971948321884297947156056865876538011093964765490248,73153585645201094634489255405842506608489143557374662512709473747536911129107458790775080930931836642,74984706041882473590637996262925782120950788337998024446673364293086556156549553672564475959848357322,121686752178068729361177036195884362895106261684161332260819043209624932971681942598266327213885474951,1043179562954109336524068094881324787711923521114099033094063106165081566096274995892031818133092824,43281207166966731134899276554433362020525394944212150666979487805326709207439661819024662659533800947,71450825349096858755334880148708955901813609910677844044413517951976271241906690307806979400172680706,47163331700437694675552658813395231036321474754535741936617962054047740213969133645091280482151352990]
  u := [5915872810158460951910620707546246878104328231740938775410983410819506364034839768072975672601763310,87918140617683758158791814906254176203352034943575457321497837963789611212392270325026280982632592677,99290465088425478031467605587112041923152822874557534655984260308886032172583157159482144557836729078,82661740770255042854808584753255012423674802523360659346308103848940902683232654027127441619437757879,76669971834637579929653029422171690284736377682802621192959982279670145482150905846715389688333628061,773795907108571021904270915417799768940654686357025784290775886786426652355183997666954232657772872,112725806455437749331012257192585363339858500997964311556731076839761974796290082979183774942386513054,45985718531928595926659407885201647417032848395803392308375005923188576027640615844826188041290330601,54934722141999540392686635431453379981254950962084703860978255583867574134303050702523969614110962783,116141897909638464560307725589691289814333477251117258440049478292853632377414778273555684726357285828]
  v := [95408254078429676281897727492999120228545848647014602448525970023505464656206852232612288394124685787,65057176278826321375910045703571091189374405841695949002269600434732781041158665855328895338326849067,33963829507409936853523318206685703213330917030314374062232530362024297855042882318433221566785022563,36590436122879471158880762951549060333777609857331221432208352836654719731039884654824282035854021086,97664446849786480941520486795244179467088168470691458107667979256728548949524750500921375596460978968,120446804256508341510640060435372084499348861543915817584417127107834013678486327872318570568152123008,19007323807117273607411853010804701688459591971509614933790901484229497836833877535841511256147647721,13401751555075355731653455654255477162655241022965685730512269497906354677855987982756914716287516109,43065900400901029121678993358844823714289721423115597877239569923412486721619693359114158204186040866,92800229356209369119115275194097806082515666034596512914028904991786399697558728966695388356788743257]
  w := [2821863059833514348239584746041782759768067339974548706105210201359650047617307214245643040676214672,25704863617615806925881742673952966017981566670434760825015526327991427518748282646539926754827737541,80236289349277864538920968859810376077098345224487354705796749640099414160908777493316652943064240733,99494312204132809982082796138540617758264060375939942477962087333589830604687035306543659526572298924,47314132781270567247664361294691474143777876973796421593124723917432981280610976888566015117174352525,29838215319362932427656115539797575037675245671967318781415986825638337863174410006345353849706837480,31326525630868148076218560970992780398849010477003099309288881500630545808081517510949624263580758043,24659759540328647815091891310899401508770522616073409469686949243940533324906812434786334513575910198,98604999393160774585843250889483899685047891669490235312640821689625858805273123068476741214433478595,111123803619550246414909147590410429191483192804271177364300564160589560445561151690875304229415995666]
  left := 162938794071146512027891952839239736655706048690068612180920751753445749452627302526940057125193836157968398437821383424940096225804839
  right := 108325130113125785973035496336934394278745976808197246745236714545698114096116209451076527172803309678846588189481301932760394573611264
  other := 106750908582865248508068875454314363457192191265535134246001627838115091507408072268837983055694030140766144805726564315878025146288401
theorem forced11 : valid d11 = true := by decide +kernel
def d12 : Join where
  b := 10
  h := 5
  p := 22
  q := 14
  r := 25
  s := 39
  g := 4
  a := 22
  d := 47
  i := 8
  j := 5
  old := [115645990684657488719537007166251686593800244478892473979248275263185879933765269685304857467128131713,122173025115015019295965294467893219000588624376745181231002176961113867500757078527326776843865694272,108235735128606401133818164029083177420522017156896501421452912489935857651151018780739581464603192180,118337130705458052970903084987279602545154196650786374936206019448070072527655652611192565128072186759,111168945308581946408496669244162781481753113008148717106914549199458194289254465237486254098715013357,115575996169041682392500156745510988828119520526954491190291797484511624080362027242789991198087191490,44951778475341047094821262666395260790263041597158086052384900152298458114310605914380792952602865670,110797992777142716804025828347940462007984785738740075189739705811016161362742872040070831216122683759,108845550822284307281416276071229899819088734767179784059127023089849504353880058927742949916927328515,122173025115015019295965294467893219000588624376745181231002176961113867500757078527326776843865694272,72432186671803400072508893258841678286206301604860342181574239064354166966791256704572732846267977090,121865114847989397116085337380266260180658408108517724217622205835112750149808226512660420273049202881,119813293693940033295398484880396467260434843648906364149287277933432057003982964214940919041107689607,109084213483317752088472288287817345442469466042978934554356665391004894218288322814495834231758926190,109057255719215119765440647996993176430857418223431661168428800236797104510382741213010602591277210613,89361173468946306536024728106695326297205552551541081130241417929684954807720130718777817104591045036,113253127091324951149224228165591411810417063198596125043848639011778991135118205647013644573761534788,34227990923744192740135114294996552202582248008219474425619013219494323802660572679262789078189092160,46129191937968426802079491730466091342276936706130565438777701073341346689456584767606954063173525568,106896420933447536987597092089937308381963114932274217572143052199925521286920612379134335084567208000,119848546090391693882816845622698285557895366237332471481927807950520712923798094318568970369085743168,27979659321886960925595008125952106609801532946665022646069267218928408621843879730723811496395808832,118413449935170368878803146991034665404013590903391467038477844059935335216593684055274551919078318178,122138307369019775591096541973903415616191527002901540876645137245657042179953572561789754424353890368,8373440150671058181067854319807963407714337588224060784336720174557164032253317125465409300589573914,41857742386572861109314961346137716728767573074344006655230673762648124795820331568747857400997442472,68571096898613949533370880141040116766696918801664404981427756428437877378620067527370421679200991525,12092743434169148227917365904741460103184812438510820463062141124838814923720298791146299538317279253,23436384955650244855941325084801345869608567108398866036286186229238742872177328205055497379381925927,84740238238092962156912399136465024252478397871746162124514620135136189198806009594856024723258515556,96972087869479954891680409317345518644204622572221554525663535180521652218593245735666574813820685637,105604936609756154465479829324089789386326343771823548981489228894190803011371587367231040616218716807,64630959899865910131115523237759114900915367005013388129128760238907557324070449162222674468917786022,22885079453504413872265649196135849113642093644295032134726101847547370076179551327662400158568605649,73513663340114805932593229763613801198034352458108484426265540922330314162338712496550857363344000159,23025554162684557197255929471777754337654967823534733092579328233749287166153313645278317855666788613,66722393163296715811255443617517192143511643876321180620563687239046739335629456732745569532598656299,30661849484486338260171975808323672046028428850750811740609884853178491118228920999948875976943409759,101335763977884812750480772854481886106772789738641050207804067678301859164274321503380967558530286055,112376170707760420584011623036470464625406678578798186660117897382566024202676500675159677585219302035,92918294831450418334747091054886266586424247758332550076343079561796273643656424433244923027846943539,92383595020081458379937362842599237756202646194773754384185845890531601310961601683967209220361978614,55438810283751702081412536735920981044280792777532663300803365952507154275236224756154478073901148488,11977245810433076209886186712619422910573494513899800298544168560775998964992488357890058470657200914,66694123384387863540955466163736658673547907057546102807420326013056291373433013459430255283634591339]
  u := [25580793958433658705216041595756298851901172113449063399213008468564775612736315477092127049540474854,38460841908958792189081969357552847968805421515984940123077019554249539379383796869969934476012039534,86192305813058949029207852025472106575359384437888554545284135153113237147195394827101891347150111752,59786873916269182548810359864961348298883776003797407669772775883319197425544704708245171883318479031,73779197590024386345209371929030489986687009830674401860331689399615470767180288430807448928667240784,13281926471252366192625839352019181788509428379805993041825921351710103032356575545699525802620809543,67811843890863933776371129978823729864608282721824462074734529333018254385904449040359985598963672611,26631654454142405922665671290074890169868589957663257856902243277553130429654560607852850371879049858,102155813179815491941657077144573867868923648682257892026194169200815701008679255691178154737358253492,45647190538271358413567765278763157980908552730270002246261729532604668864556308057809740711642684247]
  v := [8845996209193389447188725721899530177388790028342116793124204650403711019085895279195067792418841969,122151628093222287849078685764717516918504482391865675727790936862274009214161363487119802792318206383,6085991122931344200272265968232117074407458487350700466094181319902113746485042082693932319584775659,103982358098507025861313535959314332985963814459995739049834516181087837106327417198876286865785348236,92562342572841987996423610355418942323253423209979033257749976177033843715775051962438090602325015400,49903234268727055790603448267690803943134236796659759787481368535523304431796752461492382000748332012,74921210322253848194315804462164044878990383516251434250716233062379848889333028007154855087764969178,101004132761174065203966586941779954298552164756445270049783583007741983563019463803308564864299768055,16512376737314400821268786724436014776814340524897064061815321447613488040951641191224703378298991445,66945330238791370191690734891707489672547017454967340398451439293085364048907704248892389992229517922]
  w := [20342111811448834392067209796686832154505374705240312573478203015895804798355477529601458036550001366,122127345396021534162754820602252782048749921235942464338079827133851767037470525285523477762617940888,30699272193809860584861026113505940035520830017045635072109785026665385498481168804331051241260132915,36775896825433991888228014883541234531369650200699951388884248552791796098540213527655576437507244500,79165962975405200933244049658031410559017688858060414645471712982699223727390005996904892552188863874,60495087107106810727680173256740963061427926512513043552881136954750018074528168156439565184334987403,115622600069494587619860854660577833169381185303078674536685327550689848591663048414029572476063974299,120870746364696467410364727770176803600866704410972539260723386018952528904661161069187395777357952238,113759270036040540960122135583386939502051699161249541130902242146675250958822912572597322950806138999,96467292899174321126971117858435043772472347606088124462955404406914327006673796504574590049604024202]
  left := 425929509112342340452458893045146164395981469243376119117403269874673695388675172722410609130840079738840801461418462514790036750550052
  right := 409093270020873580572493755080430710138128139339686229807635040787319891172769356633913701831404968083456967439492274606105718586556546
  other := 113848087563449460874877898725922343615218035982031970061226418803264169141759370126813240268816917358159471266122637378763006660649492
theorem forced12 : valid d12 = true := by decide +kernel
def d13 : Join where
  b := 10
  h := 6
  p := 26
  q := 14
  r := 34
  s := 27
  g := 6
  a := 26
  d := 31
  i := 4
  j := 3
  old := [115645990684657488719537007166251686593800244478892473979248275263185879933765269685304857467128131713,122173025115015019295965294467893219000588624376745181231002176961113867500757078527326776843865694272,89911612603878463748610668503668460762722452980202198877527930845685995178329117289006720539775499331,80238734473445887784895065026772916519115720559219826149530908948458839617937484343978410796072308743,51408574601794266402464643921341865054465222162335327559002393080135460564642071572618914998055797186,121933462642109999487001883389626295164034682714256529012226053312649593709272351887398705292533301619,117618032624909186172768402956327937335010705578558954969986660335364367166517208284598345094002712793,62332296727135702212874773725327326130324566830459713518504949505979664355372347615584520989579616518,1134391468918021650146335116159584910156741321018124715127159094850460728900911649524513215856536817,122173025115015019295965294467893219000588624376745181231002176961113867500757078527326776843865694272,9528694618820849458501551123672046896579344116549143345379862679171793478563025443533335622804999367,82188201891561838556829803363181658505621963458401997032105239595014329440129239398007714535606352948,111236796120815873525730448102248745774887181471314200668139245038378153383902269187726419925041099073,98114028375106387468975185753030273297897340580460851571475757790514559048654372390428326122124415216,43416620902349538664454557102953562016376498343057837616939393229463139945116351208157908992740311218,11032398301391357370059001223410846844827126884654019765625072790760275316919921601972113561435507780,27165388832131812743628091299783323143809920560068874830747032746777316414115934540272715380006859138,49489149291037387982871926652794895611560780255034254094375182939962311493970360970295334121098715200,117775803772091771932895880308916251649102558681627809721124881619712806173404570364144885590144065600,67415570686777268920034743661040262509391866266740748948108885366647047720079158483132219589435072576,54399241146160956764923131558286767094312521749145269788141656746680496302674168659525486876545523776,41278782247729208532565750338334951374050828300495770732573250273123889465854052383659791337858542208,120590617630840367250683095193604313108207910058606311970119834246477347227060205096031159425165910080,47738098825046987919997406635814089912717345810618091538405147712400804674854589164755347608722743372,891270166926579443336877702150701493968221340853695950312302666292294152733699492849965572687213023,95803196619953475299951142509836713729644160624938545760683263162682965942420990442890693273219871909,37990709293479586162213009636338844920815050929621990755770460621744926674347292114725983474940226598,55862688083448429149201617668517089956510528447554337172988233868653461782439915440593692183241579202,112619042206318715394049105790972787479277937907734260326756421348908574820540917854770563352205148949,106552973804281461221584366268148636334755637319946392881305437650166679622835081946212617142705460067,91337809838011114502250156661390104688185268588086358008347999731619148513142026702638970406753942372,71509537201899052378826140126931907415584142542410747778037955971401824006082063769152758153038845871,35960986825044771149676124298691013873192169215974195296690678250518779370540342924982470745934302190,7864356506040928539667779128567167644535486087660552764614388779063499507670674792504820201979963074,100059512982813966810774388998094309902273428791674045831488283244758760220949581414900582977988043091,105611328746854712695583430989753414189683950602776394314533595582943776215379804903823856942095407720,27834446226917688660279913228099428131289709503557906114229131536876859594968321861608900101836724710,59956475859229357678826655161876827602306023264195686458639833664111679481917472374707037557028860853,81497536739270015505750938888136438819902650971580442927471015102434637136230916841450555182105547477,112029167346620718947991269989486918251549027861701775049640387695094032782278005808892689232360777697,43150557617930592587565234502785847013831448482121219280093006229859817731652171797289016148108169576,44950552824949763921988635101398460806743483334404866593087118819521902776894816939081899102812045986,7829086580734181998375053395310011753442547039214590152796259022488367933542717669179700125053920695,34176982347688746532383852245247318777731194895243073419417426423135020540562921431833751764054127168,80033463381758083707650171650166386449190310046733932270174359667839637573962239182036721525944755887]
  u := [102027446902119328183123103947264836156961479080559106296062013158512454396418005600355246962826641701,39903788132120398478139778199540596615564816450642971358211347168040922348788504868521648608220740651,27444346668730554720134109908062577987286368575726925241812513347281196702878708990999856040727140272,73656336309794784873154308295072855705758667258572466228696864456747905234931695181400267026730107330,87616412158617645939370636564927027942769683330915664594109708869342444177913432845092210759207233838,68054348084452231516416905564215971367213135386923703504549571107221151875996915898633285948270897298,66295967918362470479926588925987687883171264487275926571004876712340261861838467562454595997870801906,8220209174531837426745051274771470231633278128170806749793250958554430133848429138352035423577324140,58041219292641398831432101221077747587049075820118329291487062567654693708447592033552731594353449459,102896467361157769814902194436505275395121572894350879095688294216770181020038694678594218690594557083]
  v := [83748417679344071442414775483599618531886754274251609961575226811298542257444618131922871033692265909,46192562226769165574680919797123570913656622693814375934956470351836959645990776306538375872231656426,11872698557604539953161489846956535255301060090542512155347299485521793769670724530123270325350699682,89192208234687515532749055242364290421928826762373033745577780041368417364923373260164542255750936225,94588300101832134861668312952057759238925419763034161439822976509963154661712111313322761644040685440,99811527412737182534736538229984188287777502822794703956974448244750866512292684778058273011058930845,95303628698875841922533813753400138464025649105323694245674374614539969322614823735753501082009783660,4013448804868605794931439072625869905206975611340979607031227862811852774375787730892178791023024287,38176648193903140952022537013548896847297515058497174971503867319003550281969809379276793029852556311,18839579667365049888280052221448375233830016042086435239408396159371847421935483164244777822855227756]
  w := [29537909129856899972800385759665707757409434772985243444076702152543807392339760984166473455564379553,107964659157373707150080397838389483918057877337185266356632913381869033420051869017083326249711963511,85008363369993228566323995666071704001858140053611983384582291903618285901720570487889161198799758529,2744761358059396808146818403831108893906212524558598151009735693014138607172180401704682109529974132,13308337902941403257026395592477767620047296025192524705334807695488837150074926628182307255045535446,22854830281025970969052916787536329672548558317491675767010548385609264671092602285754206976400581614,97269387111108566888924576940032259791884239240302525905795688725578816056533306814149097368738662850,45338655942503024497674399848255252528998797709646614883903998453216753092162009563666792478903215236,104133826325625720539305849645867966474341087767097412809198627595888609889728134436573632444035084572,18652537374711454203161593700037676600092324922520957756689505975920097511556827921377598274473138997]
  left := 182669765408836576022879834002842142940961952606845428974194366999575209183636033105805530208196034651887602333637339886328699762967698
  right := 282608130392097874491984913381305510640837715071421221203493387084758036026341550150104829604901024603943654853242519159553335566338088
  other := 253246222719374821574754602386613654361131950276196054234138582275866646506483834675483931161002013623264303112554386787941347091891766
theorem forced13 : valid d13 = true := by decide +kernel
def d14 : Join where
  b := 10
  h := 1
  p := 29
  q := 55
  r := 46
  s := 14
  g := 40
  a := 29
  d := 38
  i := 0
  j := 5
  old := [115645990684657488719537007166251686593800244478892473979248275263185879933765269685304857467128131713,122173025115015019295965294467893219000588624376745181231002176961113867500757078527326776843865694272,111020628081294676510102348210864391360509680725456230942517946214444441311547062291363960227334679927,745340929427940284950278517350877997800689338850228209033370144239913472905129630402523439368457095,106697814824821916896745692791440060526141376582998678083256319996797569999205237786166884809936236789,119889112891798125383155016433471446540068276939093821668066667576527016672111003024492475058704620994,43398473716921178070009974670625042093571445344222096634826431199520336843784297080718494140390064134,2317813044064301924624567114182206598530071750928129153946899965460301984101585945282325212452381047,116019270839796333134959786859423112889279219343252633621187139092303870468585029345878301505901560067,122173025115015019295965294467893219000588624376745181231002176961113867500757078527326776843865694272,116056050134281686564730425224233683599737360604441766793165413085557671127850240919744398490289061954,113749203698288911710067272300652699019592320235707932271027498260970716170927436897163566441148215489,3992074085874045733058484108835602849929690550684844806667959003999223124252369195852431589979455623,111066525738948775111672436314524356386221230030129641800602581810876733824121455785681117842691338614,4503602299230171234276291208330529199870082926895029566253680127023284851315586110183117122080300507,58748753444451971209367248783610431572055796225349542791400659116089191869559855560566827895515054516,106732525249523365565133981879639269253977138348023797817649874354759291954466064396721631744496205124,34682996122166594383951822918700114699716593966475722162299774947497457402754158912131615865921348672,120763273671307214771423896410873176339518592345425742902378953781563823928118686155722477707400585280,122173025115015019295965294467893219000588624376745181231002176961113867500757078527326776843865694272,122173025115015019295965294467893219000588624376745181231002176961113867500757078527326776843865694272,122172819651418302294579767720224303833814517688167271722723530212845495968955409407506690868362616896,122173025045756790747065529155466651627748473203931597045109797621654094613189895488666154504110743642,122173025115015019295965294467893219000588624376745181231002176961113867500757078527326776843865694272,54332281252615304540833754217916991157793727312055686842577657236483707155473732284133642240668055174,107526675629036335120754091152924376209312467329922885589097157578603376505281092725766380889237299689,2480176674203191347995652659690532221172716351511468056009703405401520504022971460563289548297135658,72339224882429909676591045088990284540328754088615806961327245296950649854942930152927743814329752883,22470980800469026480771017141823407476762406418156218660231194408504753736993748712488851082588632409,37993177290571889843782126534591094376115340730665696618788944173418191526358560677284781777579074468,95421058722149444604204561061796570024364385775897815842164738104506589358263434021951183694031092675,2478897359796502196521368808132765763935052625318678064397783865331437328359897124162334581756184683,54992633572656040761778259142278476394739914933043109678566004585492417954048149681287060037584711842,78387704486104625305354898472276184505435874134856396664008491440967110458818331317465019502270556317,32476976992080917100561247599008040398091770597431565111468161249807288421953574898837780206202312847,94381366091401042886923972720184785558321244298628742738449986408997802534514143357850845863763053027,115144311818507547389703036132618068065491561100398424969618277777422942080211255226751597658953918769,101374021686431354014876551919951039709590434408074110529452525639591399741666555356395607988745709778,56071055787402630784685430322201323810831571075358205558305315805886874812298384611944179951279403226,79127112948507591158554928682245894630070537019689040869891182153163586653721957352283811988708537293,22662442040356725028599148203994206280154470683291936220645113715440098672200734560359924422469613248,99769164297707525100134145664984094291904405530966916809073448630714223052078159624515908591140676246,86471414440698574012486584108923539757121857661947753647555129565721738707888843565526975784311905313,88591474378166505246843971293969528530762110633729065897979847786368432742431489905827204452206401226,79907517000136880902108219763097590295079707758212260375671335235336289456411468260983993474893297415]
  u := [121137771558063186787886373629859144325875940882425345443280756694806571313752765417422964488176200522,98053294553415167176917357136208395293150153154336988781921412856488693270298250455432311700851169041,55078263779592823861441699468827136486145857642130477964181045681271377091221232713403747615649593524,29213374791433143258472000725380273628472030004998291180775474853332368299351041448391653244319672362,58101662345816522475747110198696544053819297294689675139986035902712489180978977595344378794937203936,36093734281126199325363368210984463514006696963386253361722979345815741450040985496438901787700576432,80399384926835002856411772570561910175704701638968262419367606910557723501298444908436345336413405908,27432086299957841792555548179811122347884334465279165040306082182152895271158740988847711757326715116,14255881847214267200306611342700923065736722557462930272930067199979459318442124136246267555479496048,111695907308955578274821210923857229035347691140220676597222790518739479991371098383520958443103059340]
  v := [103740758591284495639844130487678367552244986738722551681005210437023429259056964378145771720845601218,66425553429895715164974586836887997829015427625529036237368192548377583472631650033668151713612369230,82126467225989110852618337492754939865373693607625917729403722489245650735087565110327622250822190066,111213691250972356840811029173393107953677359543178682431263852505134727377114043917089024424552493847,40985239310849360097989905200866448664456922507224335773792853992488262343694291471043999260989503041,34528128283130249733447160158633544688849226082100772914737092306700601164622736651612135044600097412,190121794092316828050408926227757963806267745689266785491930977049924907404957033209405786473243695,116997248263438583374315094344590365501082824585503045090330486741832002544473269680544178520319013726,18017830104725543484168403704791400787124641387088843880159124518514405989053301170050554304710968329,45637262887309599756867402068116768033940623495044662526084968108082834751259058599891452573716658768]
  w := [45599380754897808334212431746408575372307414095219873217370118275543130846834512210174566985618052823,105211442294849876970273909325336489619530598844403469178111818055326163846831049048390175515078314844,70882794915668996112766649857729284859321182759416311702632614050292819998608247835134806633385749547,40117249423779047734380206168956546440369270730713457546216745693646683554753920685271539467536966599,8276692716429007513913821881501945139601368274801391235479162812082701262662151711569381360718970885,706771758994659461157900813461580307482340544730458939002572496920303386186119248517779829670638195,23289507632813750119813842034728354057460350882476988958932115248035714841261902057202462795860843794,4565815739753543313528693745393225398508075144494754031926381302796928086204327542533084655345317704,66452424525679918273735221250469657830546896578943595209217158675908042035150799478151404510227638417,110920285309608605308804764208324988279359952662360290333482481828192223593303748753598232993767848330]
  left := 235880250739144605388200425637715295521334551984838166243903778719933207504728535461856230924141148829953921632839104371948349004804354
  right := 9229135525570925192130432988395734761118333677616150023102641386858050992918442517310332890524410343049880047294186386458010845783059
  other := 275862191370658024774623675472631737963627827594546044256792248411730045376157493323958169714963761890535300690613726125189984719872343
theorem forced14 : valid d14 = true := by decide +kernel
end Data

end S870

#print axioms S870.Layer.same
#print axioms S870.Layer.diff
#print axioms S870.Layer.realPossible
#print axioms S870.Layer.force
#print axioms S870.Layer.different
#print axioms S870.Layer.crossing
#print axioms S870.Layer.symK
#print axioms S870.Layer.initial
#print axioms S870.Layer.truePass
#print axioms S870.Layer.only
#print axioms S870.Layer.twoByTwo
#print axioms S870.Layer.detect
#print axioms S870.Layer.routeUnique
#print axioms S870.Layer.reverse
#print axioms S870.Layer.routeMove
#print axioms S870.Layer.collision
#print axioms S870.Layer.path
#print axioms S870.Layer.interior
#print axioms S870.Layer.transport
#print axioms S870.Layer.shadow
#print axioms S870.Polynomial.useEntry
#print axioms S870.Polynomial.cycleRows
#print axioms S870.Polynomial.pathRow
#print axioms S870.Polynomial.fit16
#print axioms S870.Polynomial.fit17
#print axioms S870.Polynomial.fit18
#print axioms S870.Polynomial.fit19
#print axioms S870.Polynomial.fit20
#print axioms S870.Polynomial.fit21
#print axioms S870.Polynomial.fit22
#print axioms S870.Count.major
#print axioms S870.Count.budget16
#print axioms S870.Count.detect16
#print axioms S870.Count.budget17
#print axioms S870.Count.detect17
#print axioms S870.Count.budget18
#print axioms S870.Count.detect18
#print axioms S870.Count.budget19
#print axioms S870.Count.detect19
#print axioms S870.Count.budget20
#print axioms S870.Count.detect20
#print axioms S870.Count.budget21
#print axioms S870.Count.detect21
#print axioms S870.Count.budget22
#print axioms S870.Count.detect22
#print axioms S870.Count.aggregate
#print axioms S870.Count.globalBounds
#print axioms S870.Count.claw20
#print axioms S870.Count.rootLoss
#print axioms S870.Count.capacity
#print axioms S870.Count.tenRoots
#print axioms S870.Count.transpose
#print axioms S870.Count.fewMisses
#print axioms S870.Count.cover
#print axioms S870.Data.forced3
#print axioms S870.Data.forced4
#print axioms S870.Data.forced5
#print axioms S870.Data.forced6
#print axioms S870.Data.forced7
#print axioms S870.Data.forced8
#print axioms S870.Data.forced9
#print axioms S870.Data.forced10
#print axioms S870.Data.forced11
#print axioms S870.Data.forced12
#print axioms S870.Data.forced13
#print axioms S870.Data.forced14
