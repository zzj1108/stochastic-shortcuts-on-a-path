import Std
/- Study 858. Lift edges, their rebasing, and second moments.
   The host-to-grid construction and triangle incidence counts are
   specified separately in the paper. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace S858
variable {V : Type}
def tot (l : List V) (f : V → Nat) := (l.map f).sum
def op (l : List V) (H : V → V → Nat) (f : V → Nat) (x : V) :=
  tot l (fun y => H x y * f y)
def bit (n : Nat) := if n = 0 then 0 else 1
theorem bit_spec (n : Nat) : bit n ≤ 1 ∧ (bit n = 0 ↔ n = 0) := by
  unfold bit; split <;> omega
theorem tcons (x : V) (l : List V) (f : V → Nat) :
    tot (x::l) f = f x + tot l f := by simp [tot]
theorem tconst (l : List V) (n : Nat) : tot l (fun _ => n) = l.length*n := by
  induction l with
  | nil => simp [tot]
  | cons a l ih => rw [tcons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
theorem tadd (l : List V) (f g : V → Nat) :
    tot l (fun y => f y + g y) = tot l f + tot l g := by
  induction l with
  | nil => simp [tot]
  | cons a l ih => rw [tcons,tcons a l f,tcons a l g,ih]; omega
theorem tscale (l : List V) (n : Nat) (f : V → Nat) :
    tot l (fun y => n*f y) = n * tot l f := by
  induction l with
  | nil => simp [tot]
  | cons a l ih => rw [tcons,tcons a l f,ih,Nat.mul_add]
theorem tle (l : List V) {f g : V → Nat} (h : ∀ x, f x ≤ g x) : tot l f ≤ tot l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => rw [tcons,tcons a l g]; exact Nat.add_le_add (h a) ih
theorem teq (l : List V) {f g : V → Nat} (h : ∀ x, f x = g x) : tot l f = tot l g := by
  rw [funext h]
theorem singled (l : List V) (f g : V → Nat) (h : ∀ y, f y ≤ g y)
    {x : V} (hx : x ∈ l) : tot l f + g x ≤ tot l g + f x := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [tcons,tcons a l g]
    rcases List.mem_cons.mp hx with rfl | hin
    · have := tle l h; omega
    · have := ih hin; have := h a; omega
theorem swap (l m : List V) (f : V → V → Nat) :
    tot l (fun x => tot m (f x)) = tot m (fun y => tot l (fun x => f x y)) := by
  induction l with
  | nil => change 0 = tot m (fun _ => 0); rw [tconst,Nat.mul_zero]
  | cons a l ih => simp only [tcons,ih,tadd]
theorem adjoint (l : List V) (H : V → V → Nat) (sym : ∀ x y, H x y = H y x)
    (f g : V → Nat) :
    tot l (fun x => f x * op l H g x) = tot l (fun x => g x * op l H f x) := by
  unfold op
  simp only [← tscale]
  rw [swap l l (fun x y => f x * (H x y * g y))]
  apply teq
  intro x; apply teq; intro y
  rw [sym y x]
  ac_rfl
theorem evenSum (l : List V) (M : V → V → Nat)
    (sym : ∀ x y, M x y = M y x) (diag : ∀ x, M x x = 0) :
    tot l (fun x => tot l (M x)) % 2 = 0 := by
  induction l with
  | nil => simp [tot]
  | cons a l ih =>
    have h : tot l (fun x => M x a) = tot l (M a) := teq l (fun x => sym x a)
    simp only [tcons,tadd,h,diag]
    omega

-- Two cells of a fibre are recorded in order.
structure Flag (V : Type) where
  a : V
  b : V

structure Bundle (V R : Type) where
  row : V → R
  H : V → V → Prop
  sym : ∀ {x y}, H x y → H y x
  diff : ∀ {x y}, H x y → row x ≠ row y
  matchRow : ∀ {x y z}, H x y → H x z → row y = row z → y = z
  unique : ∀ {x y u v}, x ≠ y → H x u → H y u → H x v → H y v → u = v
namespace Bundle
variable {R : Type} (B : Bundle V R)
def valid (u : Flag V) := B.row u.a = B.row u.b ∧ u.a ≠ u.b
def edge (u v : Flag V) := B.valid u ∧ B.valid v ∧ B.H u.a v.b ∧ B.H u.b v.a
theorem reverse {u v : Flag V} (h : B.edge u v) : B.edge v u :=
  ⟨h.2.1,h.1,B.sym h.2.2.2,B.sym h.2.2.1⟩
theorem separate {u v : Flag V} (h : B.edge u v) : B.row u.a ≠ B.row v.a :=
  fun eq => B.diff h.2.2.1 (eq.trans h.2.1.1)
theorem rowUnique {u v w : Flag V} (p : B.edge u v) (q : B.edge u w)
    (eq : B.row v.a = B.row w.a) : v = w := by
  have ea := B.matchRow p.2.2.2 q.2.2.2 eq
  have eb := B.matchRow p.2.2.1 q.2.2.1 (p.2.1.1.symm.trans (eq.trans q.2.1.1))
  cases v; cases w; simp_all only [Flag.mk.injEq, and_self]
theorem noSquare {u v w t : Flag V} (ne : u ≠ v)
    (a : B.edge u w) (b : B.edge v w) (c : B.edge u t) (d : B.edge v t) :
    w = t := by
  by_cases h : u.a = v.a
  · have k : u.b ≠ v.b := by
      intro e; apply ne; cases u; cases v; simp_all only [Flag.mk.injEq, and_self]
    have k' := B.unique k a.2.2.2 b.2.2.2 c.2.2.2 d.2.2.2
    exact B.rowUnique a c (congrArg B.row k')
  · have k := B.unique h a.2.2.1 b.2.2.1 c.2.2.1 d.2.2.1
    exact B.rowUnique a c (a.2.1.1.trans ((congrArg B.row k).trans c.2.1.1.symm))
theorem noSidePath {u v w : Flag V} (ne : u ≠ v)
    (p : B.edge u w) (q : B.edge v w) : B.row u.a ≠ B.row v.a :=
  fun h => ne (B.rowUnique (B.reverse p) (B.reverse q) h)
end Bundle

-- Index the column matchings and specify the labels of an actual cell.
structure Panel (R C : Type) where
  Q : C → C → R → R
  inv : ∀ a b x, Q b a (Q a b x) = x
  idQ : ∀ a x, Q a a x = x
  free : ∀ {a b}, a ≠ b → ∀ x, Q a b x ≠ x
  latin : ∀ {a b c x}, Q a b x = Q a c x → b = c
namespace Panel
variable {R C : Type} (G : Panel R C)
def sq (a b : C) (x : R) := G.Q a b (G.Q a b x)
def path (x q : R) (a s j d : C) :=
  x ≠ q ∧ a ≠ j ∧ G.sq a j x = q ∧ G.Q a d x = q ∧ G.Q s j x = q
-- At base z-a the cell in old row x is a start. Its crossed edge uses
-- the two cells (x,a) and (u,j). Its target (q,j) is reached via (x,s).
def route (x q : R) (a s j : C) :=
  x ≠ q ∧ a ≠ j ∧ G.Q s j x = q ∧
    ∃ u, G.Q a j x = u ∧ G.Q a j u = q
theorem changeBase (x q : R) (a s j d : C) (proj : G.Q a d x = q) :
    G.path x q a s j d ↔ G.route x q a s j := by
  constructor
  · rintro ⟨h,k,e,_,w⟩
    exact ⟨h,k,w,_,rfl,e⟩
  · rintro ⟨h,k,w,u,rfl,e⟩
    exact ⟨h,k,e,proj,w⟩
theorem cancel {x q : R} {a b : C} (h : G.Q a b x = q) : G.Q b a q = x :=
  h ▸ G.inv a b x
theorem orient {x q : R} {a s j d : C} (p : G.path x q a s j d) :
    G.path q x j d a s := by
  obtain ⟨h,k,e,p1,p2⟩ := p
  refine ⟨Ne.symm h,Ne.symm k,?_,G.cancel p2,G.cancel p1⟩
  rw [← e]; simp only [sq,G.inv]
theorem proper {x q : R} {a s j d : C} (p : G.path x q a s j d) :
    a ≠ s ∧ j ≠ d ∧ a ≠ d ∧ s ≠ j := by
  obtain ⟨h,k,e,p1,p2⟩ := p
  have f : G.Q a j x ≠ q := fun eq =>
    G.free k (G.Q a j x) (e.trans eq.symm)
  constructor
  · intro t; subst s; exact f p2
  refine ⟨?_,?_,?_⟩
  · intro t; subst d; exact f p1
  · intro t; subst d; exact h ((G.idQ _ _).symm.trans p1)
  · intro t; subst s; exact h ((G.idQ _ _).symm.trans p2)
theorem onePerTarget {x q r : R} {a s j d t : C} (p : G.path x q a s j d)
    (p' : G.path x r a s j t) : q = r ∧ d = t := by
  have e := p.2.2.1.symm.trans p'.2.2.1
  exact ⟨e,G.latin (p.2.2.2.1.trans (e.trans p'.2.2.2.1.symm))⟩
theorem onePerRow {x q : R} {a s j d b c : C} (p : G.path x q a s j d)
    (p' : G.path x q a s b c) : j = b ∧ d = c :=
  ⟨G.latin (p.2.2.2.2.trans p'.2.2.2.2.symm),G.latin (p.2.2.2.1.trans p'.2.2.2.1.symm)⟩
theorem squareOrStep {a j : C} (h : a ≠ j) (x : R) :
    G.sq a j x ≠ G.Q a j x := G.free h (G.Q a j x)
end Panel
-- An active graph is a subgraph of the crossed lift.
theorem uniform (l : List V) (f : V → Nat) (h : ∀ x ∈ l, f x = 0) :
    tot l f = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [tcons,h a List.mem_cons_self,ih (fun x t => h x (List.mem_cons_of_mem _ t)),Nat.zero_add]
theorem singleOne (l : List V) (nd : l.Nodup) (f : V → Nat)
    (bin : ∀ x, f x ≤ 1) (only : ∀ x y, f x = 1 → f y = 1 → x=y) :
    tot l f ≤ 1 := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have n := List.nodup_cons.mp nd
    rw [tcons]
    by_cases h : f a = 1
    · have z : ∀ x ∈ l, f x = 0 := by
        intro x hx
        by_cases w : f x = 1
        · exact False.elim (n.1 ((only x a w h) ▸ hx))
        · have := bin x; omega
      rw [uniform l f z]; omega
    · have := bin a; have := ih n.2; omega
theorem delta [DecidableEq V] (l : List V) (nd : l.Nodup) (x : V) (n : Nat) :
    tot l (fun y => if x = y then n else 0) = if x ∈ l then n else 0 := by
  induction l with
  | nil => simp [tot]
  | cons a l ih =>
    have hn := List.nodup_cons.mp nd
    rw [tcons,ih hn.2]
    by_cases e : x = a
    · subst x; simp [hn.1]
    · simp [e]
theorem tleMem (l : List V) {f g : V → Nat} (h : ∀ x ∈ l, f x ≤ g x) :
    tot l f ≤ tot l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [tcons,tcons a l g]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih (fun x t => h x (List.mem_cons_of_mem _ t)))

structure Active {V R : Type} (B : Bundle V R) where
  L : List (Flag V)
  nd : L.Nodup
  M : Flag V → Flag V → Nat
  sym : ∀ x y, M x y = M y x
  bin : ∀ x y, M x y ≤ 1
  inside : ∀ {x y}, M x y = 1 → B.edge x y

namespace Active
variable {R : Type} {B : Bundle V R} (G : Active B)
def deg (x : Flag V) := tot G.L (G.M x)
def co (x y : Flag V) := tot G.L (fun w => G.M x w * G.M y w)
def sqMass := tot G.L (fun x => G.deg x * G.deg x)
def arcs := tot G.L G.deg
def tri := tot G.L (fun x => tot G.L (fun y => G.M x y * G.co x y))
def sides [DecidableEq R] (x y : Flag V) :=
  if B.row x.a = B.row y.a then 1 else 0
-- Force G as an argument of rowMass through the vertex list.
def rowMass [DecidableEq R] :=
  tot G.L (fun x => tot G.L (sides (B := B) x))
theorem diagonal (x : Flag V) : G.M x x = 0 := by
  have := G.bin x x
  by_cases h : G.M x x = 1
  · exact False.elim (B.separate (G.inside h) rfl)
  · omega
theorem handshake : G.arcs % 2 = 0 := evenSum G.L G.M G.sym G.diagonal
theorem codegree {x y : Flag V} (h : x ≠ y) : G.co x y ≤ 1 := by
  apply singleOne G.L G.nd
  · intro w; simpa using Nat.mul_le_mul (G.bin x w) (G.bin y w)
  · intro w t hw ht
    have ones : ∀ z, G.M x z * G.M y z = 1 → G.M x z = 1 ∧ G.M y z = 1 := by
      intro z p; have := G.bin x z; have := G.bin y z
      by_cases e : G.M x z = 0
      · simp [e] at p
      · rw [show G.M x z=1 by omega,Nat.one_mul] at p; omega
    have a := ones w hw; have b := ones t ht
    exact B.noSquare h (G.inside a.1) (G.inside a.2) (G.inside b.1) (G.inside b.2)
theorem sameRow {x y : Flag V} (h : x ≠ y) (r : B.row x.a = B.row y.a) :
    G.co x y = 0 := by
  apply uniform
  intro w _
  by_cases p : G.M x w = 1
  · by_cases q : G.M y w = 1
    · exact False.elim (B.noSidePath h (G.inside p) (G.inside q) r)
    · have := G.bin y w; rw [p,Nat.one_mul]; omega
  · have := G.bin x w; rw [show G.M x w=0 by omega,Nat.zero_mul]
theorem coSelf (x : Flag V) : G.co x x = G.deg x := by
  apply teq; intro w
  have := G.bin x w
  by_cases h : G.M x w = 1
  · rw [h]
  · rw [show G.M x w=0 by omega]
theorem pair [DecidableEq (Flag V)] [DecidableEq R] (x y : Flag V) :
    G.co x y + G.M x y + sides (B := B) x y ≤
      1 + G.M x y * G.co x y + (if x = y then G.deg x else 0) := by
  unfold sides
  by_cases e : x = y
  · subst y; simp [G.diagonal,G.coSelf,Nat.add_comm]
  rw [if_neg e]
  have m := G.bin x y; have := G.codegree e
  by_cases hit : G.M x y = 1
  · rw [if_neg (B.separate (G.inside hit)),hit,Nat.one_mul]; omega
  rw [show G.M x y=0 by omega,Nat.zero_mul]
  split
  · rename_i r; rw [G.sameRow e r]; omega
  · omega
theorem coTotal :
    tot G.L (fun x => tot G.L (G.co x)) = G.sqMass := by
  have h : ∀ x, tot G.L (G.co x) = op G.L G.M G.deg x := by
    intro x; unfold co op
    rw [swap G.L G.L (fun y w => G.M x w * G.M y w)]
    apply teq; intro w
    unfold deg; rw [← tscale]
    apply teq; intro y; rw [G.sym y w]
  rw [funext h]
  have eq := adjoint G.L G.M G.sym (fun _ => 1) G.deg
  have one : ∀ x, op G.L G.M (fun _ => 1) x = G.deg x := by
    intro x; unfold op deg; simp
  simp only [one,Nat.one_mul] at eq
  exact eq
theorem moment [DecidableEq R] :
    G.sqMass + G.rowMass ≤ G.L.length*G.L.length + G.tri := by
  classical
  have a := tleMem G.L
    (f := fun x => tot G.L (G.co x) + G.deg x + tot G.L (sides (B := B) x))
    (g := fun x => G.L.length + tot G.L (fun y => G.M x y * G.co x y) + G.deg x)
    (by
      intro x hx
      have k := tle G.L (G.pair x)
      rw [tadd,tadd,tadd,tadd,tconst,delta G.L G.nd,if_pos hx,Nat.mul_one] at k
      exact k)
  rw [tadd,tadd,tadd,tadd,tconst,G.coTotal] at a
  unfold rowMass tri; omega
end Active

-- Integer supports of the parabola, for both degrees and row sizes.
theorem tangent (d k : Nat) : (2*k+1)*d ≤ d*d + k*(k+1) := by
  by_cases h : d ≤ k
  · have a := Nat.mul_le_mul (show d ≤ k from h) (show k+1-d ≤ k+1-d from Nat.le_refl _)
    have b : d*(k+1-d)+d*d = d*(k+1) := by
      rw [← Nat.mul_add,Nat.sub_add_cancel (show d ≤ k+1 by omega)]
    have c : k*(k+1-d)+k*d = k*(k+1) := by
      rw [← Nat.mul_add,Nat.sub_add_cancel (show d ≤ k+1 by omega)]
    rw [Nat.mul_add d k 1,Nat.mul_one,Nat.mul_comm d k] at b
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]; omega
  · have a := Nat.mul_le_mul (show k+1 ≤ d by omega) (show d-k ≤ d-k from Nat.le_refl _)
    have b : (k+1)*(d-k)+(k+1)*k = (k+1)*d := by rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
    have c : d*(d-k)+d*k = d*d := by rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
    rw [Nat.mul_comm (k+1) k,Nat.add_mul k 1 d,Nat.one_mul] at b
    rw [Nat.mul_comm d k] at c
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]; omega
theorem aggregate (l : List V) (f : V → Nat) (k : Nat) :
    (2*k+1)*tot l f ≤ tot l (fun x => f x * f x) + l.length*(k*(k+1)) := by
  have a := tle l (fun x => tangent (f x) k)
  rw [tscale,tadd,tconst] at a; exact a
theorem rowPenalty (r : List Nat) (h : r.length = 56) :
    5*tot r id ≤ tot r (fun a => a*a) + 336 := by
  have a := aggregate r id 2
  rw [h] at a; exact a
theorem localCap (d l k e : Nat) (route : d+l=55) (used : k+e=l)
    (nonempty : 0 < l → 0 < k) (one : k=1 → l ≤ 53+d) :
    e ≤ 53 ∧ 54*e+53*d ≤ 2915 := by omega
theorem supportBound (d k e peak : Nat) (mass : k+e+d = 55)
    (projection : peak ≤ k) : e + peak + d ≤ 55 := by omega
theorem rectangleCap (used e d r : Nat) 
    (h : used+e+d=55) (fit : r ≤ used) (cap : e ≤ 53) :
    e + (r+d-2) ≤ 53 := by omega

-- n is the number of vertices left after isolated vertices and single
-- edge components are removed. Each edge contributes two to n+e.
def high (d : Nat) := if 12 ≤ d then 1 else 0
def plus (d : Nat) := d-12
def minus (d : Nat) := 12-d
theorem splitDegree (d : Nat) : d + minus d = 12 + plus d := by unfold minus plus; omega
theorem highCount (d : Nat) : 1 ≤ high d + minus d := by
  unfold high minus; split <;> omega
theorem improvedTangent (d : Nat) : 23*d + 2*plus d ≤ d*d + 132 := by
  have a := tangent d 11; have b := tangent d 12
  unfold plus; omega
theorem lowCost (d : Nat) : minus d * d ≤ 11*minus d := by
  by_cases h : d ≤ 11
  · rw [Nat.mul_comm 11]; exact Nat.mul_le_mul_left _ h
  · rw [show minus d=0 by unfold minus; omega]; omega
theorem jointRow (r h : Nat) (le : h ≤ r) :
    7*r + 3*h ≤ r*r + h*r + 12 := by
  have a := tangent r 3
  by_cases e : 3 ≤ r
  · have b := Nat.mul_le_mul_left h e; rw [Nat.mul_comm h 3] at b; omega
  · have z : r=0 ∨ r=1 ∨ r=2 := by omega
    rcases z with z|z|z <;> subst r <;> omega
theorem jointRows (l : List (Nat × Nat)) (le : ∀ p ∈ l, p.2 ≤ p.1) (n : l.length=56) :
    7*tot l Prod.fst + 3*tot l Prod.snd ≤
    tot l (fun p => p.1*p.1) + tot l (fun p => p.2*p.1) + 672 := by
  have a := tleMem l (f := fun p => 7*p.1+3*p.2)
    (g := fun p => p.1*p.1+p.2*p.1+12) (fun p hp => jointRow _ _ (le p hp))
  rw [tadd,tscale,tscale,tadd,tadd,tconst,n] at a; exact a

namespace Active
variable {R : Type} [DecidableEq R] {B : Bundle V R} (G : Active B)
def rowAt (x : Flag V) := tot G.L (sides (B := B) x)
def trianglesAt (x : Flag V) := tot G.L (fun y => G.M x y * G.co x y)
def Z := tot G.L (fun x => minus (G.deg x))
def Y := tot G.L (fun x => plus (G.deg x))
def highs := tot G.L (fun x => high (G.deg x))
def heavyRows := tot G.L (fun x => high (G.deg x)*G.rowAt x)
theorem localMoment {x : Flag V} (hx : x ∈ G.L) :
    op G.L G.M G.deg x + G.rowAt x ≤ G.L.length + G.trianglesAt x := by
  classical
  have k := tle G.L (G.pair x)
  rw [tadd,tadd,tadd,tadd,tconst,delta G.L G.nd,if_pos hx,Nat.mul_one] at k
  have coRow : tot G.L (G.co x) = op G.L G.M G.deg x := by
    unfold co op
    rw [swap G.L G.L (fun y w => G.M x w * G.M y w)]
    apply teq; intro w
    unfold deg; rw [← tscale]; apply teq; intro y; rw [G.sym y w]
  rw [coRow] at k
  unfold rowAt trianglesAt; unfold deg at *; omega
theorem localHigh (n : G.L.length=144) {x : Flag V} (hx : x ∈ G.L) :
    12*plus (G.deg x) + high (G.deg x) * G.rowAt x ≤
    op G.L G.M (fun y => minus (G.deg y)) x + G.trianglesAt x := by
  by_cases h : 12 ≤ G.deg x
  · have a := G.localMoment hx; rw [n] at a
    have k := tle G.L (f := fun y => 12*G.M x y)
      (g := fun y => G.M x y * G.deg y + G.M x y * minus (G.deg y)) (by
        intro y; dsimp only
        rw [← Nat.mul_add,Nat.mul_comm 12]
        apply Nat.mul_le_mul_left; have := splitDegree (G.deg y); omega)
    rw [tscale,tadd] at k
    change 12*G.deg x ≤ op G.L G.M G.deg x + op G.L G.M (fun y => minus (G.deg y)) x at k
    rw [show high (G.deg x) = 1 by simp [high,h],Nat.one_mul]
    unfold plus; omega
  · rw [show high (G.deg x) = 0 by simp [high,h],Nat.zero_mul]
    unfold plus; omega
theorem heavy (n : G.L.length=144) :
    12*G.Y + G.heavyRows ≤ 11*G.Z + G.tri := by
  have a := tleMem G.L (fun x hx => G.localHigh n hx)
  rw [tadd,tscale,tadd] at a
  have b := adjoint G.L G.M G.sym (fun _ => 1) (fun x => minus (G.deg x))
  have one : ∀ x, op G.L G.M (fun _ => 1) x = G.deg x := by
    intro x; unfold op deg; simp
  simp only [one,Nat.one_mul] at b
  rw [b] at a
  have c := tle G.L (fun x => lowCost (G.deg x))
  rw [tscale] at c
  unfold Y heavyRows Z tri trianglesAt at *
  omega
theorem boundary (n : G.L.length=144)
    (rows : 7*G.L.length + 3*G.highs ≤ G.rowMass + G.heavyRows + 672)
    (e t : Nat) (ex : G.arcs = G.L.length+e) (triangles : G.tri=6*t) :
    37*e+768 ≤ 37*1584+12*t := by
  have a := G.heavy n
  have b := G.moment
  have c := tle G.L (fun x => improvedTangent (G.deg x))
  rw [tadd,tscale,tscale,tadd,tconst] at c
  change 23*G.arcs + 2*G.Y ≤ G.sqMass + G.L.length*132 at c
  have d := teq G.L (fun x => splitDegree (G.deg x))
  rw [tadd,tadd,tconst] at d
  change G.arcs + G.Z = G.L.length*12 + G.Y at d
  have f := tle G.L (fun x => highCount (G.deg x))
  rw [tconst,tadd] at f
  change G.L.length*1 ≤ G.highs + G.Z at f
  rw [n] at b c d f ex rows
  omega
end Active

theorem threshold (n e t : Nat)
    (moment : 23*(n+e) + 5*n ≤ n*n + 6*t + 132*n + 336)
    (parity : (n+e)%2 = 0) (boundary : n=144 → 37*e+768 ≤ 37*1584+12*t) (size : n ≤ 160) :
    3*e ≤ 4686 + 63*(n-144) + 2*t := by
  by_cases h : n ≤ 143
  · have := Nat.mul_le_mul_left n h; rw [Nat.mul_comm n 143] at this; omega
  by_cases h1 : n=144
  · subst n; omega
  by_cases h2 : n=145
  · subst n; omega
  have h3 : 146 ≤ n := by omega
  have a := Nat.mul_le_mul_left (n-144) size
  have b := Nat.sub_add_cancel (show 144 ≤ n by omega)
  have c := congrArg (fun y => y*n) b
  have d := congrArg (fun y => y*160) b
  simp only [Nat.add_mul,Nat.mul_comm _ 160] at a c d
  omega

namespace Active
variable {R : Type} [DecidableEq R] {B : Bundle V R} (G : Active B)
theorem numeric (r : List Nat) (len : r.length=56)
    (mass : tot r id = G.L.length) (row : tot r (fun n => n*n) = G.rowMass)
    (e t : Nat) (ex : G.arcs = G.L.length + e) (triangles : G.tri = 6*t) :
    23*(G.L.length+e) + 5*G.L.length ≤
    G.L.length*G.L.length + 6*t + 132*G.L.length + 336 := by
  have a := aggregate G.L G.deg 11
  change 23*G.arcs ≤ G.sqMass + G.L.length*132 at a
  rw [ex,Nat.mul_comm _ 132] at a
  have b := rowPenalty r len
  rw [mass,row] at b
  have c := G.moment; rw [triangles] at c
  omega
theorem compact (r : List Nat) (len : r.length=56)
    (mass : tot r id = G.L.length) (row : tot r (fun n => n*n) = G.rowMass)
    (e t : Nat) (ex : G.arcs = G.L.length + e) (triangles : G.tri = 6*t)
    (rows : 7*G.L.length + 3*G.highs ≤ G.rowMass + G.heavyRows + 672)
    (small : G.L.length ≤ 160) :
    3*e ≤ 4686 + 63*(G.L.length-144) + 2*t := by
  have p := G.handshake; rw [ex] at p
  exact threshold _ _ _ (G.numeric r len mass row e t ex triangles) p (fun h => G.boundary h rows e t ex triangles) small
end Active

structure Frame where
  n : Nat
  e : Nat
  t : Nat
  short : n ≤ 160 → 3*e ≤ 4686 + 63*(n-144) + 2*t

namespace Frame
def spill (a : Frame) := a.n-144
theorem smallOfSum (l : List Frame) (s : tot l spill ≤ 16) :
    ∀ a ∈ l, a.n ≤ 160 := by
  intro a h
  have w := singled l (fun _ => 0) spill (fun _ => Nat.zero_le _) h
  rw [tconst,Nat.mul_zero,Nat.zero_add,Nat.add_zero] at w
  unfold spill at *; omega
theorem star (l : List Frame) (z o : Nat) (len : l.length=57)
    (routes : 57*1568 ≤ tot l e + 6*z) (copies : tot l t ≤ 2*o) :
    1026 ≤ 18*z + 4*o + 63*tot l spill := by
  by_cases h : tot l spill ≤ 16
  · have f := tleMem l (f := fun a => 3*a.e)
      (g := fun a => 4686 + 63*spill a + 2*a.t)
      (fun a ha => a.short (smallOfSum l h a ha))
    rw [tscale,tadd,tadd,tconst,len,tscale,tscale] at f
    omega
  · omega
theorem oneLarge (l : List Frame) (h : 1026 ≤ 63*tot l spill) :
    ∃ a ∈ l, 145 ≤ a.n := by
  apply Classical.byContradiction; intro no
  have e : tot l spill = 0 := by
    apply uniform; intro x hx
    have lo : ¬145 ≤ x.n := fun he => no ⟨x,hx,he⟩
    unfold spill; omega
  omega
end Frame

structure Star where
  through : Nat
  outside : Nat
  spill : Nat
  bound : 1026 ≤ 18*through + 4*outside + 63*spill
theorem global (l : List Star) (P : Nat) (n : l.length=3250)
    (inCopies : tot l Star.through = 10*P)
    (outCopies : tot l Star.outside ≤ 540*P) :
    3334500 ≤ 2340*P + 63*tot l Star.spill := by
  have h := tle l (f := fun _ => 1026)
    (g := fun a => 18*a.through + 4*a.outside + 63*a.spill) (fun a => a.bound)
  rw [tconst,n,tadd,tadd,tscale,tscale,tscale] at h
  omega
theorem concentrated (P W : Nat) (h : 3334500 ≤ 2340*P + 63*W) :
    (W = 0 → 1425 ≤ P) ∧ (W ≤ 52928 → 1 ≤ P) := by omega
theorem localConcentrated (P z o s : Nat) (h : 1026 ≤ 18*z+4*o+63*s)
    (count : z+o ≤ P) :
    (s = 0 → 57 ≤ P) ∧ (P = 0 → 17 ≤ s) := by omega
theorem spread (l : List Star) (n : l.length=3250)
    (zero : ∀ a ∈ l, a.through + a.outside = 0) :
    55250 ≤ tot l Star.spill := by
  have h := tleMem l (f := fun _ => 17) (g := Star.spill) (by
    intro x hx; change 17 ≤ x.spill; have := zero x hx; have := x.bound; omega)
  rw [tconst,n] at h; exact h
theorem rounded (a : Star) : 153 ≤ 9*a.through + 2*a.outside + 9*a.spill := by
  have := a.bound; omega
theorem roundedGlobal (l : List Star) (P : Nat) (n : l.length=3250)
    (inCopies : tot l Star.through = 10*P)
    (outCopies : tot l Star.outside ≤ 540*P) :
    55250 ≤ 130*P + tot l Star.spill := by
  have h := tle l rounded
  rw [tconst,n,tadd,tadd,tscale,tscale,tscale] at h
  omega

-- The finite incidence budget at a single start. If all targets use
-- just one slot the unused row and column must be discounted.
structure Start where
  d : Nat
  used : Nat
  e : Nat
  peak : Nat
  balance : used+e+d=55
  occupied : 0 < used+e → 0 < used
  alone : used=1 → used+e ≤ 53+d
  column : peak ≤ used
def Start.loss (a : Start) := a.peak+a.d-2
theorem adjusted (a : Start) : a.e + a.loss ≤ 53 := by
  have b := localCap a.d (a.used+a.e) a.used a.e (by have := a.balance; omega)
    rfl a.occupied a.alone
  exact rectangleCap a.used a.e a.d a.peak a.balance a.column b.1
theorem edgeCap (l : List Start) (n : l.length=3136) :
    tot l Start.e + tot l Start.loss ≤ 166208 := by
  have b := tle l adjusted
  rw [tadd,tconst,n] at b; exact b
theorem allEdges (l : List Start) (n : l.length = 92625*3136) :
    tot l Start.e + tot l Start.loss ≤ 15395016000 := by
  have b := tle l adjusted
  rw [tadd,tconst,n] at b; exact b

namespace Panel
variable {R C : Type} (G : Panel R C)
def link (u v : R × C) := u.2 ≠ v.2 ∧ G.Q u.2 v.2 u.1 = v.1
theorem linkBack {u v : R × C} (h : G.link u v) : G.link v u :=
  ⟨Ne.symm h.1,G.cancel h.2⟩
theorem linkDifferent {u v : R × C} (h : G.link u v) : u.1 ≠ v.1 :=
  fun he => G.free h.1 u.1 (h.2.trans he.symm)
theorem linkMatch {u v w : R × C} (a : G.link u v) (b : G.link u w)
    (h : v.1 = w.1) : v = w :=
  Prod.ext h (G.latin (a.2.trans (h.trans b.2.symm)))
def Sparse := ∀ {x y u v : R × C}, x ≠ y → G.link x u → G.link y u →
  G.link x v → G.link y v → u = v
def grid (h : G.Sparse) : Bundle (R × C) R where
  row := Prod.fst
  H := G.link
  sym := G.linkBack
  diff := G.linkDifferent
  matchRow := G.linkMatch
  unique := h
def flag (x : R) (a b : C) : Flag (R × C) := ⟨(x,a),(x,b)⟩
theorem embedding (h : G.Sparse) {x q : R} {a s j d : C} (p : G.path x q a s j d) :
    (G.grid h).edge (flag x a s) (flag q j d) := by
  obtain ⟨i,k,m,n⟩ := G.proper p
  exact ⟨⟨rfl,fun e => i (congrArg Prod.snd e)⟩,⟨rfl,fun e => k (congrArg Prod.snd e)⟩,
    ⟨m,p.2.2.2.1⟩,⟨n,p.2.2.2.2⟩⟩
theorem slotInjective {x q : R} {a j d s t : C} (p : G.path x q a s j d)
    (h : G.path x q a t j d) : s = t :=
  G.latin ((G.cancel p.2.2.2.2).trans (G.cancel h.2.2.2.2).symm)
end Panel
-- Supply ordinary row counts instead of the high-row inequality.
namespace Active
variable {R : Type} [DecidableEq R] {B : Bundle V R} (G : Active B)
theorem frameBound (p : List (Nat × Nat)) (len : p.length=56)
    (le : ∀ v ∈ p, v.2 ≤ v.1) (mass : tot p Prod.fst = G.L.length)
    (highs : tot p Prod.snd = G.highs)
    (row : tot p (fun v => v.1*v.1) = G.rowMass)
    (mixed : tot p (fun v => v.2*v.1) = G.heavyRows)
    (e t : Nat) (ex : G.arcs = G.L.length+e) (triangles : G.tri=6*t)
    (small : G.L.length ≤ 160) :
    3*e ≤ 4686+63*(G.L.length-144)+2*t := by
  have a := jointRows p le len
  rw [mass,highs,row,mixed] at a
  apply G.compact (p.map Prod.fst) (by simpa) _ _ e t ex triangles a small
  · simpa only [tot,List.map_map,Function.comp_def,id_eq] using mass
  · simpa only [tot,List.map_map,Function.comp_def] using row
end Active
theorem matchedSavings (d : Nat) :
    d = (if d = 0 then 0 else 1) + (d-1) := by split <;> omega
theorem totalSavings (l : List Nat) :
    tot l id = tot l (fun d => if d = 0 then 0 else 1) + tot l (fun d => d-1) := by
  rw [← tadd]; exact teq l matchedSavings
-- The centre is the pair {3,4}, spoke r the complement of r in {0,1,2},
-- and tip r b is the pair {r,3+b}. Adjacency is disjointness.
inductive Pet
  | hub
  | spoke (r : Fin 3)
  | tip (r : Fin 3) (b : Bool)

def pet : Pet → Pet → Prop
  | .hub, .spoke _ | .spoke _, .hub => True
  | .spoke r, .tip s _ | .tip s _, .spoke r => r = s
  | .tip r b, .tip s c => r ≠ s ∧ b ≠ c
  | _, _ => False

inductive Side (V R : Type)
  | hub
  | label (r : R)
  | cell (x : V)

namespace Bundle
variable {R : Type} (B : Bundle V R)

def augmented : Side V R → Side V R → Prop
  | .hub, .label _ | .label _, .hub => True
  | .label r, .cell x | .cell x, .label r => r = B.row x
  | .cell x, .cell y => B.H x y
  | _, _ => False

def flip (u : Flag V) : Flag V := ⟨u.b,u.a⟩
def atBit (u : Flag V) (b : Bool) : V := if b then u.b else u.a
structure Triangle (f : Fin 3 → Flag V) : Prop where
  good : ∀ i, B.valid (f i)
  links : ∀ {i j}, i ≠ j → B.edge (f i) (f j)

def place (f : Fin 3 → Flag V) : Pet → Side V R
  | .hub => .hub
  | .spoke i => .label (B.row (f i).a)
  | .tip i b => .cell (atBit (f i) b)

theorem sameFibre {u : Flag V} (h : B.valid u) (b : Bool) :
    B.row (atBit u b) = B.row u.a := by
  cases b
  · rfl
  · exact h.1.symm

theorem bitFaithful {u : Flag V} (h : B.valid u) {b c : Bool}
    (e : atBit u b = atBit u c) : b = c := by
  cases b <;> cases c
  · rfl
  · exact False.elim (h.2 e)
  · exact False.elim (h.2 e.symm)
  · rfl

theorem distinctRows {f : Fin 3 → Flag V} (T : B.Triangle f) (i j : Fin 3) :
    B.row (f i).a = B.row (f j).a ↔ i = j := by
  constructor
  · intro eq; exact Classical.byContradiction fun ne => B.separate (T.links ne) eq
  · intro eq; rw [eq]

theorem sixTips {f : Fin 3 → Flag V} (T : B.Triangle f) (i j : Fin 3) (b c : Bool) :
    B.H (atBit (f i) b) (atBit (f j) c) ↔ i ≠ j ∧ b ≠ c := by
  constructor
  · intro h
    have ij : i ≠ j := by
      intro e; subst j
      exact B.diff h ((B.sameFibre (T.good i) b).trans (B.sameFibre (T.good i) c).symm)
    refine ⟨ij, ?_⟩
    intro e; subst c
    have a := T.links ij
    cases b
    · exact (T.good j).2 (B.matchRow h a.2.2.1 (T.good j).1)
    · exact (T.good j).2 (B.matchRow a.2.2.2 h (T.good j).1)
  · rintro ⟨ij,bc⟩
    have a := T.links ij
    cases b <;> cases c
    · exact False.elim (bc rfl)
    · exact a.2.2.1
    · exact a.2.2.2
    · exact False.elim (bc rfl)

theorem tenDistinct {f : Fin 3 → Flag V} (T : B.Triangle f)
    {x y : Pet} (eq : B.place f x = B.place f y) : x = y := by
  cases x <;> cases y <;> simp only [place,Side.label.injEq,Side.cell.injEq] at eq
    <;> try contradiction
  · rfl
  · exact congrArg Pet.spoke ((B.distinctRows T _ _).mp eq)
  · rename_i i b j c
    have h := congrArg B.row eq
    rw [B.sameFibre (T.good i),B.sameFibre (T.good j)] at h
    have ij := (B.distinctRows T i j).mp h
    subst j
    rw [B.bitFaithful (T.good i) eq]

theorem inducedPetersen {f : Fin 3 → Flag V} (T : B.Triangle f) (x y : Pet) :
    B.augmented (B.place f x) (B.place f y) ↔ pet x y := by
  cases x <;> cases y <;> simp only [augmented,place,pet,B.sixTips T,
    B.sameFibre (T.good _),B.distinctRows T]

theorem mirror {f : Fin 3 → Flag V} (T : B.Triangle f) :
    B.Triangle (fun i => flip (f i)) := by
  have ok : ∀ i, B.valid (flip (f i)) := fun i =>
    ⟨(T.good i).1.symm, Ne.symm (T.good i).2⟩
  exact ⟨ok,fun {i j} ij => ⟨ok i,ok j,(T.links ij).2.2.2,(T.links ij).2.2.1⟩⟩

theorem forcedOrder {f g : Fin 3 → Flag V} (T : B.Triangle f) (S : B.Triangle g)
    (r : ∀ j, B.row (f j).a = B.row (g j).a) (a : f 0 = g 0) : f = g := by
  funext j
  by_cases h : 0 = j
  · rw [← h]; exact a
  have e := T.links h
  rw [a] at e
  exact B.rowUnique e (S.links h) (r j)

theorem twoOrders {f g : Fin 3 → Flag V} (T : B.Triangle f) (S : B.Triangle g)
    (same : ∀ j, g j = f j ∨ g j = flip (f j)) :
    (g = f ∨ g = fun j => flip (f j)) ∧ f ≠ (fun j => flip (f j)) := by
  have r : ∀ j, B.row (f j).a = B.row (g j).a := by
    intro j
    rcases same j with e|e
    · rw [e]
    · rw [e]; exact (T.good j).1
  constructor
  · rcases same 0 with e|e
    · exact Or.inl (B.forcedOrder T S r e.symm).symm
    · have a : ∀ j, B.row (flip (f j)).a = B.row (g j).a :=
        fun j => (T.good j).1.symm.trans (r j)
      exact Or.inr (B.forcedOrder (B.mirror T) S a e.symm).symm
  · intro e; exact (T.good 0).2 (congrArg Flag.a (congrFun e 0))
end Bundle

-- Use zero diagonal blocks for i=a. The same x,a,i contribution is
-- summed in two orders. No termwise equality of E and rebased E is used.
theorem regroup (l : List V) (block : V → V → Nat) (E F : V → Nat)
    (old : ∀ a ∈ l, E a = tot l (block a))
    (fresh : ∀ i ∈ l, F i = tot l (fun a => block a i)) :
    tot l E = tot l F := by
  have p := tleMem l (f := E) (g := fun a => tot l (block a)) (fun a ha => (by rw [old a ha]; exact Nat.le_refl _))
  have q := tleMem l (g := E) (f := fun a => tot l (block a)) (fun a ha => (by rw [old a ha]; exact Nat.le_refl _))
  have r := tleMem l (f := F) (g := fun i => tot l (fun a => block a i)) (fun i hi => (by rw [fresh i hi]; exact Nat.le_refl _))
  have s := tleMem l (g := F) (f := fun i => tot l (fun a => block a i)) (fun i hi => (by rw [fresh i hi]; exact Nat.le_refl _))
  exact (Nat.le_antisymm p q).trans ((swap l l block).trans (Nat.le_antisymm s r))

theorem jointStar (l : List V) (len : l.length = 57)
    (block : V → V → Nat) (E p : V → Nat) (F : V → Frame) (z o : Nat)
    (old : ∀ a ∈ l, E a = tot l (block a))
    (fresh : ∀ i ∈ l, (F i).e = tot l (fun a => block a i))
    (prev : ∀ a ∈ l, 1568 ≤ E a + 2 * p a)
    (internal : tot l p = 3*z) (external : tot l (fun i => (F i).t) ≤ 2*o) :
    1026 ≤ 18*z + 4*o + 63*tot l (fun i => (F i).spill) := by
  have h := regroup l block E (fun i => (F i).e) old fresh
  have k := tleMem l (f := fun _ => 1568) (g := fun a => E a + 2*p a) prev
  rw [tconst,len,tadd,tscale,internal,h] at k
  have a : 57*1568 ≤ tot (l.map F) Frame.e + 6*z := by
    simp only [tot,List.map_map,Function.comp_def] at k ⊢; omega
  have b : tot (l.map F) Frame.t ≤ 2*o := by
    simpa only [tot,List.map_map,Function.comp_def] using external
  simpa only [tot,List.map_map,Function.comp_def] using
    Frame.star (l.map F) z o (by simp [len]) a b

end S858

#print axioms S858.bit_spec
#print axioms S858.tcons
#print axioms S858.tconst
#print axioms S858.tadd
#print axioms S858.tscale
#print axioms S858.tle
#print axioms S858.teq
#print axioms S858.singled
#print axioms S858.swap
#print axioms S858.adjoint
#print axioms S858.evenSum
#print axioms S858.Bundle.reverse
#print axioms S858.Bundle.separate
#print axioms S858.Bundle.rowUnique
#print axioms S858.Bundle.noSquare
#print axioms S858.Bundle.noSidePath
#print axioms S858.Panel.changeBase
#print axioms S858.Panel.cancel
#print axioms S858.Panel.orient
#print axioms S858.Panel.proper
#print axioms S858.Panel.onePerTarget
#print axioms S858.Panel.onePerRow
#print axioms S858.Panel.squareOrStep
#print axioms S858.uniform
#print axioms S858.singleOne
#print axioms S858.delta
#print axioms S858.tleMem
#print axioms S858.Active.diagonal
#print axioms S858.Active.handshake
#print axioms S858.Active.codegree
#print axioms S858.Active.sameRow
#print axioms S858.Active.coSelf
#print axioms S858.Active.pair
#print axioms S858.Active.coTotal
#print axioms S858.Active.moment
#print axioms S858.tangent
#print axioms S858.aggregate
#print axioms S858.rowPenalty
#print axioms S858.localCap
#print axioms S858.supportBound
#print axioms S858.rectangleCap
#print axioms S858.splitDegree
#print axioms S858.highCount
#print axioms S858.improvedTangent
#print axioms S858.lowCost
#print axioms S858.jointRow
#print axioms S858.jointRows
#print axioms S858.Active.localMoment
#print axioms S858.Active.localHigh
#print axioms S858.Active.heavy
#print axioms S858.Active.boundary
#print axioms S858.threshold
#print axioms S858.Active.numeric
#print axioms S858.Active.compact
#print axioms S858.Frame.smallOfSum
#print axioms S858.Frame.star
#print axioms S858.Frame.oneLarge
#print axioms S858.global
#print axioms S858.concentrated
#print axioms S858.localConcentrated
#print axioms S858.spread
#print axioms S858.rounded
#print axioms S858.roundedGlobal
#print axioms S858.adjusted
#print axioms S858.edgeCap
#print axioms S858.allEdges
#print axioms S858.Panel.linkBack
#print axioms S858.Panel.linkDifferent
#print axioms S858.Panel.linkMatch
#print axioms S858.Panel.embedding
#print axioms S858.Panel.slotInjective
#print axioms S858.Active.frameBound
#print axioms S858.matchedSavings
#print axioms S858.totalSavings
#print axioms S858.Bundle.sameFibre
#print axioms S858.Bundle.bitFaithful
#print axioms S858.Bundle.distinctRows
#print axioms S858.Bundle.sixTips
#print axioms S858.Bundle.tenDistinct
#print axioms S858.Bundle.inducedPetersen
#print axioms S858.Bundle.mirror
#print axioms S858.Bundle.forcedOrder
#print axioms S858.Bundle.twoOrders
#print axioms S858.regroup
#print axioms S858.jointStar
