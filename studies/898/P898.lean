import Base898
set_option maxHeartbeats 2000000
namespace S898
open Flow Bip Sum
-- Study 897 supplies the two disjoint batches of size 19. All new selections
-- are in freshly peeled subfamilies of the *same* 19-core level.
theorem bounds (g : Ledger 0) (c : C g=3136) :
    (81264≤D g → 1≤B g) ∧
    (82066≤D g → 16≤B g ∧ 98≤K g) ∧
    (82336≤D g → 21≤B g ∧ 131≤K g) ∧
    (84802≤D g → 68≤B g ∧ 432≤K g) ∧
    (85072≤D g → 74≤B g ∧ 465≤K g) ∧
    (87808≤D g → 126≤B g ∧ 799≤K g ∧ 126672≤M g) := by
  have q := exactSurplus g
  simp only [param,W] at q
  omega

theorem residual (g : Ledger 0) (c : C g=3136) (d n : Nat) (loss : d≤D g+72*n) :
    (87538≤d → n≤76 → 16≤B g) ∧
    (87808≤d → n≤76 → 21≤B g) ∧
    (87538≤d → n≤38 → 68≤B g) ∧
    (87808≤d → n≤38 → 74≤B g) ∧
    (86917≤d → n≤38 → 57≤B g) ∧
    (86840≤d → n≤76 → 3≤B g) ∧
    (86892≤d → n≤76 → 4≤B g) := by
  have q := exactSurplus g
  simp only [param,W] at q
  omega

theorem spread (d n p q r : Nat) (big : 8133216000≤d)
    (a : d≤92625*81263+(244608-81263)*n)
    (b : d≤92625*86916+(244608-86916)*p)
    (e : d≤92625*87537+(244608-87537)*q)
    (f : d≤92625*84801+(244608-84801)*r) :
    3712≤n ∧ 524≤p ∧ 160≤q ∧ 1743≤r := by omega

-- Distinct labels instead of counting duplicate occurrences of the same site.
def good (s : Site) := decide (9≤height s)
def labels (g : Ledger 0) (f : Site → Nat) := (g.sites.filter good).map f
theorem labelCount (g : Ledger 0) (f : Site → Nat) : (labels g f).length=B g := by
  unfold labels B
  rw [List.length_map]
  generalize g.sites=xs
  induction xs with
  | nil => simp [tot]
  | cons x xs ih =>
    by_cases h : 9≤height x <;> simp [good,flag,h,tot,Nat.add_comm] at ih ⊢ <;> omega

theorem atLabel (g : Ledger 0) (f : Site → Nat) {z : Nat} (p : z ∈ labels g f) :
    ∃ s ∈ g.sites, f s=z ∧ ∃ m, fits m (s.g.map Prod.fst) ∧ m.length=17 := by
  obtain ⟨s,a,e⟩ := List.mem_map.mp p
  obtain ⟨hs,h⟩ := List.mem_filter.mp a
  have k := of_decide_eq_true h
  obtain ⟨m,t,b,_⟩ := unblocked s (g.gate _ hs) [] (by
    simp only [List.length_nil,Nat.mul_zero,surplus,W]
    unfold height W at k
    omega)
  exact ⟨s,hs,e,m,t,b⟩

theorem loseOne {α : Type} [DecidableEq α] (xs : List α) (x : α) :
    xs.length≤(xs.erase x).length+1 := by
  by_cases h : x ∈ xs
  · rw [List.length_erase_of_mem h]
    omega
  · simp [List.erase_of_not_mem h]

theorem exclude (xs ban : List Nat) (nd : xs.Nodup) :
    ∃ ys : List Nat, ys.Nodup ∧ ys ⊆ xs ∧ (∀ y ∈ ys, y ∉ ban) ∧ xs.length≤ys.length+ban.length := by
  induction ban generalizing xs with
  | nil => exact ⟨xs,nd,fun _ h => h,by simp,by simp⟩
  | cons b bs ih =>
    obtain ⟨ys,h,sub,avoids,n⟩ := ih (xs.erase b) (nd.erase b)
    refine ⟨ys,h,fun _ a => List.mem_of_mem_erase (sub a),?_,?_⟩
    · intro y hy
      have k : b ∉ xs.erase b := (List.Nodup.not_mem_erase nd)
      simp only [List.mem_cons]
      exact fun e => e.elim (fun q => k (q ▸ sub hy)) (avoids y hy)
    · have := loseOne xs b
      simp only [List.length_cons]
      omega

theorem manyChoices (g : Ledger 0) (f : Site → Nat) (nd : (labels g f).Nodup)
    (ban : List Nat) (n : Nat) (enough : n+ban.length≤B g) :
    ∃ ys : List Nat, ys.Nodup ∧ n≤ys.length ∧
      ∀ y ∈ ys, y ∉ ban ∧ ∃ s ∈ g.sites, f s=y ∧
        ∃ m, fits m (s.g.map Prod.fst) ∧ m.length=17 := by
  obtain ⟨ys,h,sub,a,b⟩ := exclude _ ban nd
  rw [labelCount] at b
  exact ⟨ys,h,by omega,fun y hy => ⟨a y hy,atLabel g f (sub hy)⟩⟩

theorem options (g : Ledger 0) (c : C g=3136) (d n : Nat) (loss : d≤D g+72*n)
    (f : Site → Nat) (nd : (labels g f).Nodup) (ban : List Nat) (k : Nat)
    (casework :
      (n≤38 ∧ ban.length≤56 ∧ ((86917≤d ∧ k≤1) ∨ (87538≤d ∧ k≤12) ∨ (87808≤d ∧ k≤18))) ∨
      (n≤76 ∧ ban.length≤2 ∧ ((86840≤d ∧ k≤1) ∨ (87538≤d ∧ k≤14) ∨ (87808≤d ∧ k≤19))) ∨
      (n≤76 ∧ ban.length≤3 ∧ ((86892≤d ∧ k≤1) ∨ (87538≤d ∧ k≤13) ∨ (87808≤d ∧ k≤18)))) :
    ∃ ys : List Nat, ys.Nodup ∧ k≤ys.length ∧
      ∀ y ∈ ys, y ∉ ban ∧ ∃ s ∈ g.sites, f s=y ∧
        ∃ m, fits m (s.g.map Prod.fst) ∧ m.length=17 := by
  apply manyChoices g f nd
  obtain ⟨a,b,r,s,u,v,w⟩ := residual g c d n loss
  rcases casework with ⟨j,t,(⟨p,q⟩|⟨p,q⟩|⟨p,q⟩)⟩|⟨j,t,(⟨p,q⟩|⟨p,q⟩|⟨p,q⟩)⟩|⟨j,t,(⟨p,q⟩|⟨p,q⟩|⟨p,q⟩)⟩ <;> omega

namespace Cross
abbrev G := Geometry.Grid Nat Nat
-- Prune an opposing centre and any shared endpoint before forming the product.
-- The two tests exclude at most one entry on either side.
def trim (g : G) (w : Nat) (p : Nat) : Prop := p≠w ∧ ¬g.adj w p
theorem single (g : G) {z w a b : Nat} (d : z≠w) (x : g.adj z a) (y : g.adj z b)
    (p : ¬trim g w a) (q : ¬trim g w b) : a=b := by
  by_cases u : a=w
  · subst a
    exact (by apply Classical.byContradiction; intro h; exact q ⟨Ne.symm h,fun t => g.noTriangle y x t⟩)
  by_cases v : b=w
  · subst b
    exact (by apply Classical.byContradiction; intro h; exact p ⟨h,fun t => g.noTriangle x y t⟩)
  have A : g.adj w a := Classical.byContradiction (fun n => p ⟨u,n⟩)
  have B : g.adj w b := Classical.byContradiction (fun n => q ⟨v,n⟩)
  exact g.noSquare d x (g.symm A) y (g.symm B)

theorem prune (xs : List Nat) (d : xs.Nodup) (P : Nat → Prop)
    (one : ∀ u ∈ xs, ∀ v ∈ xs, ¬P u → ¬P v → u=v) :
    ∃ ys : List Nat, ys.Nodup ∧ ys ⊆ xs ∧ (∀ u ∈ ys, P u) ∧ xs.length≤ys.length+1 := by
  classical
  by_cases k : ∀ u ∈ xs, P u
  · exact ⟨xs,d,fun _ h => h,k,by omega⟩
  obtain ⟨u,h⟩ := Classical.not_forall.mp k
  have e : u ∈ xs := Classical.byContradiction fun a => h (fun b => (a b).elim)
  have n : ¬P u := fun a => h (fun _ => a)
  refine ⟨xs.erase u,d.erase u,fun _ m => List.mem_of_mem_erase m,?_,loseOne xs u⟩
  intro v hv
  apply Classical.byContradiction
  intro t
  have eq := one v (List.mem_of_mem_erase hv) u e t n
  exact (d.not_mem_erase (a:=u)) (eq ▸ hv)

structure Fan (g : G) (z : Nat) where
  points : List Nat
  simple : points.Nodup
  edge : ∀ p ∈ points, g.adj z p

theorem trimmed (g : G) (z w : Nat) (d : z≠w) (f : Fan g z) :
    ∃ ys : List Nat, ys.Nodup ∧ ys ⊆ f.points ∧ (∀ u ∈ ys, trim g w u) ∧
      f.points.length≤ys.length+1 := by
  apply prune f.points f.simple
  exact fun a ha b hb => single g d (f.edge a ha) (f.edge b hb)

-- A path across the two fans has an external middle. At this middle no
-- second pair of the same two trimmed fans can occur.
theorem uniqueBridge (g : G) {z w x p q p' q' : Nat}
    (A : g.adj z p) (B : g.adj w q) (C : g.adj x p) (D : g.adj x q)
    (a : g.adj z p') (b : g.adj w q') (c : g.adj x p') (d : g.adj x q')
    (u : trim g w p) (v : trim g z q) :
    x≠z ∧ x≠w ∧ ¬g.adj z x ∧ ¬g.adj w x ∧ p=p' ∧ q=q' := by
  have m : x≠z := fun e => v.2 (e ▸ D)
  have n : x≠w := fun e => u.2 (e ▸ C)
  exact ⟨m,n,fun e => g.noTriangle A e C,fun e => g.noTriangle B e D,
    g.noSquare m C (g.symm A) c (g.symm a),g.noSquare n D (g.symm B) d (g.symm b)⟩

-- At a single left endpoint exclude the row and column coincidences and
-- a possible direct neighbour. Each can remove at most one entry.
structure Board (g : G) where
  cell : Nat → Prop
  row : Nat → Nat
  col : Nat → Nat
  r : ∀ {z a b}, cell z → cell a → cell b → g.adj z a → g.adj z b → row a=row b → a=b
  c : ∀ {z a b}, cell z → cell a → cell b → g.adj z a → g.adj z b → col a=col b → a=b
  route : ∀ {a b}, cell a → cell b → row a≠row b → col a≠col b → ¬g.adj a b →
    ∃ x, cell x ∧ g.adj x a ∧ g.adj x b

theorem perRow (g : G) (h : Board g) {p w : Nat} (cp : h.cell p) (cw : h.cell w)
    (dif : p≠w) (ys : List Nat) (d : ys.Nodup)
    (ok : ∀ q ∈ ys, h.cell q ∧ g.adj w q) :
    ∃ qs : List Nat, qs.Nodup ∧ qs ⊆ ys ∧ ys.length≤qs.length+3 ∧
      ∀ q ∈ qs, ∃ x, h.cell x ∧ g.adj x p ∧ g.adj x q := by
  classical
  obtain ⟨u,a,b,c,e⟩ := prune ys d (fun q => h.row p≠h.row q) (by
    intro i I j J m n
    exact h.r cw (ok i I).1 (ok j J).1 (ok i I).2 (ok j J).2
      ((Classical.byContradiction m).symm.trans (Classical.byContradiction n)))
  obtain ⟨v,f,k,l,t⟩ := prune u a (fun q => h.col p≠h.col q) (by
    intro i I j J m n
    exact h.c cw (ok i (b I)).1 (ok j (b J)).1 (ok i (b I)).2 (ok j (b J)).2
      ((Classical.byContradiction m).symm.trans (Classical.byContradiction n)))
  obtain ⟨s,j,r,o,y⟩ := prune v f (fun q => ¬g.adj p q) (by
    intro i I j J m n
    exact g.noSquare dif (Classical.byContradiction m) (g.symm (ok i (b (k I))).2)
      (Classical.byContradiction n) (g.symm (ok j (b (k J))).2))
  refine ⟨s,j,fun _ m => b (k (r m)),by omega,?_⟩
  intro q m
  exact h.route cp (ok q (b (k (r m)))).1 (c q (k (r m))) (l q (r m)) (o q m)

-- A newly used edge can serve at most two of the three pairs of colours.
structure Bits where
  a : Bool
  b : Bool
  c : Bool
def side (p q u v : Bool) : Nat :=
  if ((p != q) && !u && !v) || ((u != v) && !p && !q) then 1 else 0
def hits (x y : Bits) := side x.a x.b y.a y.b + side x.a x.c y.a y.c + side x.b x.c y.b y.c
theorem onlyTwo : ∀ a b c d e f : Bool, hits ⟨a,b,c⟩ ⟨d,e,f⟩ ≤ 2 := by decide +kernel

-- The vertex and colour pair are fixed. Local numbers refer to paths
-- paid at this vertex, in three possible ways.
structure Charge where
  a : Nat
  b : Nat
  left : Bool
  right : Bool
  outA : Nat
  outB : Nat
  mid : Nat
  thickA : left=true → 2≤a
  thickB : right=true → 2≤b
  l : outA ≤ (if left then (if right then 2 else 4)*b else 0)
  r : outB ≤ (if right then (if left then 2 else 4)*a else 0)
  cross : mid≤1
  route : 0<mid → left=false ∧ right=false ∧ 0<a ∧ 0<b

def paidHere (u : Charge) := u.outA+u.outB+u.mid
def overlap (u : Charge) := u.a*u.b
theorem charged (u : Charge) : paidHere u ≤ 2*overlap u := by
  rcases u with ⟨a,b,x,y,l,r,m,A,B,L,R,C,D⟩
  change l+r+m≤2*(a*b)
  have p (s : 2≤a) : 2*b≤a*b := Nat.mul_le_mul_right b s
  have q (s : 2≤b) : 2*a≤a*b := by
    rw [Nat.mul_comm a b]
    exact Nat.mul_le_mul_right a s
  have t (i : 0<a) (j : 0<b) := Nat.mul_pos i j
  cases x <;> cases y <;> simp at A B L R D <;> omega

theorem bill (us : List Charge) : tot us paidHere ≤ 2*tot us overlap := by
  induction us with
  | nil => simp [tot]
  | cons a l h =>
    have := charged a
    simp only [tot,List.map_cons,List.sum_cons] at *
    omega

def eligible (p : Bits × Bits) := hits p.1 p.2
theorem otherBill (es : List (Bits × Bits)) : tot es eligible ≤ 2*es.length := by
  induction es with
  | nil => simp [tot]
  | cons e es ih =>
    have k : eligible e ≤ 2 := onlyTwo e.1.a e.1.b e.1.c e.2.a e.2.b e.2.c
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem rows (x : List Nat) (v : Nat → Nat) (t : Nat) (d : ∀ p ∈ x, t≤v p) :
    x.length*t≤tot x v := by
  induction x with
  | nil => simp [tot]
  | cons a x h =>
    have u := h fun p hp => d p (by simp [hp])
    have y := d a (by simp)
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

structure ProductCount (m n : Nat) where
  pts : List Nat
  count : Nat → Nat
  left : m≤pts.length+1
  per : ∀ p ∈ pts, n≤count p+4

def num {m n : Nat} (a : ProductCount m n) := tot a.pts a.count
theorem rectangle {m n : Nat} (a : ProductCount m n) : (m-1)*(n-4)≤num a :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le_iff_le_add.mpr a.left))
    (rows _ _ _ (fun p hp => Nat.sub_le_iff_le_add.mpr (a.per p hp)))

-- Incidence identities use lists of local charges and edge masks.
theorem triple (ab : ProductCount 19 19) (ac bc : ProductCount 17 19)
    (us : List Charge) (es : List (Bits × Bits))
    (cover : num ab+num ac+num bc≤tot us paidHere+tot es eligible) :
    750≤num ab+num ac+num bc ∧ 375≤tot us overlap+es.length := by
  have := rectangle ab
  have := rectangle ac
  have := rectangle bc
  have := bill us
  have := otherBill es
  omega

end Cross
namespace Cross
-- Price a single pair without the third colour. At a common endpoint
-- neither side can spend a ticket after pruning.
def pairLimits (u : Charge) :=
  (u.right=true → u.outA=0) ∧ (u.left=true → u.outB=0) ∧
  u.outA≤2*u.b ∧ u.outB≤2*u.a
theorem pairCost (u : Charge) (ok : pairLimits u) : paidHere u≤overlap u := by
  rcases u with ⟨a,b,x,y,l,r,m,A,B,L,R,C,D⟩
  change l+r+m≤a*b
  simp only [pairLimits] at ok
  have p (s : 2≤a) : 2*b≤a*b := Nat.mul_le_mul_right b s
  have q (s : 2≤b) : 2*a≤a*b := by
    rw [Nat.mul_comm a b]
    exact Nat.mul_le_mul_right a s
  have t (i : 0<a) (j : 0<b) := Nat.mul_pos i j
  cases x <;> cases y <;> simp at A B L R D ok <;> omega

theorem pairBill (us : List Charge) (ok : ∀ u ∈ us, pairLimits u) :
    tot us paidHere ≤ tot us overlap := by
  induction us with
  | nil => simp [tot]
  | cons a l ih =>
    have t := ih fun _ h => ok _ (List.mem_cons_of_mem _ h)
    have z := pairCost a (ok a (by simp))
    simp only [tot,List.map_cons,List.sum_cons] at *
    omega

theorem onePair {m : Nat} (n : m=17 ∨ m=19) (r : ProductCount m 19)
    (us : List Charge) (ok : ∀ u ∈ us, pairLimits u) (e : Nat)
    (cover : num r≤tot us paidHere+e) :
    15*(m-1)≤tot us overlap+e ∧ (m=19 → 270≤tot us overlap+e) ∧
      (m=17 → 240≤tot us overlap+e) := by
  have := rectangle r
  have := pairBill us ok
  rcases n with h|h <;> omega

-- Nine vertices and the two reversed routes. Outer pentagon, spokes,
-- then the step-two cycle on the inner five. Only required edges matter.
def pet (g : G) :=
  ∃ a b c d e f h i j k : Nat, [a,b,c,d,e,f,h,i,j,k].Nodup ∧
   g.adj a b ∧ g.adj b c ∧ g.adj c d ∧ g.adj d e ∧ g.adj e a ∧
   g.adj a f ∧ g.adj b h ∧ g.adj c i ∧ g.adj d j ∧ g.adj e k ∧
   g.adj f i ∧ g.adj i k ∧ g.adj k h ∧ g.adj h j ∧ g.adj j f

-- Tags are the seven disjoint parts given by distance from v and first
-- branch from v: v, z, w, k, children of z, of w, of k.
theorem reverse (g : G) (v z w k p q r s x y : Nat) (tag : Nat → Nat)
    (V : tag v=0) (Z : tag z=1) (W' : tag w=2) (K' : tag k=3)
    (P : tag p=4) (Q : tag q=5) (R' : tag r=4) (S : tag s=5)
    (X : tag x=6) (Y : tag y=6) (pr : p≠r) (qs : q≠s)
    (vz : g.adj v z) (vw : g.adj v w) (vk : g.adj v k)
    (zp : g.adj z p) (zr : g.adj z r) (wq : g.adj w q) (ws : g.adj w s)
    (pq : g.adj p q) (rs : g.adj r s)
    (px : g.adj p x) (sx : g.adj s x) (ry : g.adj r y) (qy : g.adj q y)
    (kx : g.adj k x) (ky : g.adj k y) : pet g := by
  have xy : x≠y := by
    intro he
    subst y
    exact g.noTriangle pq px (g.symm qy)
  refine ⟨z,p,q,w,v,r,x,y,s,k,?_,zp,pq,g.symm wq,g.symm vw,vz,zr,px,qy,ws,vk,
    ry,g.symm ky,kx,g.symm sx,g.symm rs⟩
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or]
  have off : ∀ {a b}, tag a≠tag b → a≠b := fun h e => h (congrArg tag e)
  simp only [not_false_eq_true, and_true]
  repeat' first | constructor | exact pr | exact qs | exact xy | (apply off; omega)

-- The factors four at a shared cell come from BOTH directions of BOTH owners.
-- Reversing a path cannot cause a second red-blue payment.
theorem identified (g : G) {x y p q i j k l : Nat}
    (h : g.owns i x p) (e : g.owns j x q) (d : i≠j)
    (a : g.owns k y p) (b : g.owns l y q) : x=y ∧ i=k ∧ j=l := by
  have r := (Geometry.mixed g h e d).2.2.1 y (g.edge a) (g.edge b)
  subst y
  exact ⟨rfl,g.unique h a,g.unique e b⟩
theorem opposite (g : G) {x y p q i j k l : Nat}
    (h : g.owns i x p) (e : g.owns j x q) (d : i≠j)
    (a : g.owns k y q) (b : g.owns l y p) (sep : i≠l) : False :=
  sep (identified g h e d b a).2.1

theorem far (g : G) {x y z : Nat} (a : g.adj x y) (b : g.adj x z) : ¬g.adj y z :=
  fun t => g.noTriangle b a t

theorem spare (T E M U : Nat) (force : 375≤T+E) (mixed : M=4*T) (cap : E≤U) :
    1500≤M+4*U ∧ (U≤100 → 1100≤M) ∧ (M≤400 → 275≤U) := by omega

theorem globalCharge (n T E : Nat) (b : 160≤n) (per : 375*n≤T+E) :
    60000≤T+E ∧ 240000≤4*T+4*E := by omega
end Cross

namespace Select
-- Rectangle identities are natural numbers. Source and target batches use
-- the same numbering even after the core has been recomputed.
structure Batch (k : Nat) where
  z : Nat
  send : List Nat
  edges : List Edge
  size : edges.length=k
  left : (edges.map Prod.fst).Nodup
  right : (edges.map Prod.snd).Nodup
  range : send.length≤k ∧ k≤2*send.length
  separate : (send++edges.map Prod.snd).Nodup

def used {k : Nat} (b : Batch k) := b.send++b.edges.map Prod.snd
def avoids {k : Nat} (b : Batch k) (xs : List Nat) := ∀ x ∈ used b, x ∉ xs

structure Family where
  area : Nat
  book : List Nat → Ledger 0
  lab : List Nat → Site → Nat
  cells : ∀ xs, C (book xs)=3136
  damage : ∀ xs, area≤D (book xs)+72*xs.length
  distinct : ∀ xs, (labels (book xs) (lab xs)).Nodup
  valid : Batch 17 → Prop
  decode : ∀ xs, ∀ s ∈ (book xs).sites, ∀ m, fits m (s.g.map Prod.fst) → m.length=17 →
    ∃ r : Batch 17, r.z=lab xs s ∧ r.edges=m ∧ valid r ∧ avoids r xs

theorem sizes (p q : Batch 19) (r : Batch 17) :
    84≤(used p++used q++used r).length ∧ (used p++used q++used r).length≤110 := by
  have := p.range
  have := q.range
  have := r.range
  simp only [used,List.length_append,List.length_map,p.size,q.size,r.size]
  omega

theorem extend (f : Family) (p q : Batch 19) (d : 87538≤f.area) :
    ∃ zs : List Nat, zs.Nodup ∧ (if 87808≤f.area then 19 else 14)≤zs.length ∧
     ∀ y ∈ zs, y≠p.z ∧ y≠q.z ∧ ∃ r : Batch 17, r.z=y ∧ f.valid r ∧
       avoids r (used p++used q) := by
  let xs := used p++used q
  have n : xs.length≤76 := by
    have := p.range
    have := q.range
    simp only [xs,used,List.length_append,List.length_map,p.size,q.size]
    omega
  obtain ⟨zs,nd,ge,h⟩ := options (f.book xs) (f.cells xs) _ _ (f.damage xs) _ (f.distinct xs)
    [p.z,q.z] (if 87808≤f.area then 19 else 14) (Or.inr (Or.inl ⟨n,by simp,by split <;> omega⟩))
  refine ⟨zs,nd,ge,?_⟩
  intro y hy
  obtain ⟨a,s,b,c,m,v,u⟩ := h y hy
  obtain ⟨r,t,_,i,j⟩ := f.decode xs s b m v u
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at a
  exact ⟨a.1,a.2,r,t.trans c,i,j⟩

theorem remote (f : Family) (p : Batch 19) (ban : List Nat) (width : ban.length≤56)
    (d : 86917≤f.area) :
    ∃ zs : List Nat, zs.Nodup ∧
    (if 87808≤f.area then 18 else if 87538≤f.area then 12 else 1)≤zs.length ∧
    ∀ y ∈ zs, y ∉ ban ∧ ∃ r : Batch 17, r.z=y ∧ f.valid r ∧ avoids r (used p) := by
  have n : (used p).length≤38 := by
    have := p.range
    simp only [used,List.length_append,List.length_map,p.size]
    omega
  obtain ⟨zs,nd,ge,h⟩ := options (f.book (used p)) (f.cells _) _ _ (f.damage _) _
    (f.distinct _) ban (if 87808≤f.area then 18 else if 87538≤f.area then 12 else 1)
    (Or.inl ⟨n,width,by split <;> first | omega | (split <;> omega)⟩)
  refine ⟨zs,nd,ge,?_⟩
  intro y hy
  obtain ⟨a,s,b,c,m,v,u⟩ := h y hy
  obtain ⟨r,t,_,i,j⟩ := f.decode _ s b m v u
  exact ⟨a,r,t.trans c,i,j⟩
end Select

namespace Stars
open Sum
variable {V : Type}

-- Partner graph at a fixed base. The core predicate is fixed before deletions.
structure Base (V : Type) where
  edge : V → V → Prop
  core : Nat → V → Prop
  mass : Nat
  nested : ∀ v, core 19 v → core 18 v

def fresh (g : Base V) (k : Nat) (X : List V) (u : V) :=
  g.core k u ∧ u ∉ X

structure Star (g : Base V) (k n : Nat) (X : List V) where
  center : V
  leaves : List V
  count : leaves.length=n
  distinct : (center::leaves).Nodup
  unused : ∀ x ∈ center::leaves, fresh g k X x
  adjacent : ∀ x ∈ leaves, g.edge center x

def Star.add {g : Base V} {k n : Nat} {X : List V} (s : Star g k n X) :=
  (s.center::s.leaves)++X

theorem size {g : Base V} {k n : Nat} {X : List V} (s : Star g k n X) :
    s.add.length = n+1+X.length := by simp [Star.add,s.count]; omega

-- Interface to Study 892, thresholds for 44 and 39 leaves, trimming excess leaves.
def Pick (g : Base V) :=
  ∀ (n : Nat) (X : List V),
    ((n≤44 ∧ 80077+72*X.length<g.mass) ∨
     (n≤39 ∧ 76604+72*X.length<g.mass)) → Nonempty (Star g 19 n X)

theorem joint (g : Base V) (p : Pick g) (d : 87538≤g.mass)
    (X : List V) (h : 84≤X.length ∧ X.length≤110) :
    ∃ s : Star g 19 (123-X.length) X, ∃ t : Star g 19 13 s.add,
    ∃ u : Star g 19 12 t.add, ∃ v : Star g 19 39 u.add, v.add.length=191 := by
  obtain ⟨s⟩ := p (123-X.length) X (by omega)
  have := size s
  obtain ⟨t⟩ := p 13 s.add (by omega)
  have := size t
  obtain ⟨u⟩ := p 12 t.add (by omega)
  have := size u
  obtain ⟨v⟩ := p 39 u.add (by omega)
  have := size v
  exact ⟨s,t,u,v,by omega⟩

theorem high (g : Base V) (p : Pick g) (d : 87765≤g.mass)
    (X : List V) (h : 84≤X.length ∧ X.length≤110) :
    ∃ s : Star g 19 (123-X.length) X, ∃ t : Star g 19 15 s.add,
    ∃ u : Star g 19 14 t.add, ∃ v : Star g 19 39 u.add, v.add.length=195 := by
  obtain ⟨s⟩ := p (123-X.length) X (by omega)
  have := size s
  obtain ⟨t⟩ := p 15 s.add (by omega)
  have := size t
  obtain ⟨u⟩ := p 14 t.add (by omega)
  have := size u
  obtain ⟨v⟩ := p 39 u.add (by omega)
  have := size v
  exact ⟨s,t,u,v,by omega⟩
end Stars

theorem lowArea (d R7 delta E : Nat)
    (old : 168*290472000+E≤6*d+16*R7+54*delta)
    (absent : d≤92625*81263) : 3637383750+E≤16*R7+54*delta := by omega

namespace Cross
-- Build the product from two lists of neighbour cells. We retain a list
-- of actual destinations and a witness of a grid route for each entry.
theorem buildRows (g : G) (h : Board g) {z w : Nat} (d : z≠w)
    (f : Fan g z) (t : Fan g w) (cw : h.cell w)
    (L : ∀ p ∈ f.points, h.cell p) (R : ∀ q ∈ t.points, h.cell q) :
    ∃ a : ProductCount f.points.length t.points.length, ∃ dest : Nat → List Nat,
     a.pts.Nodup ∧ a.pts ⊆ f.points ∧
     ∀ p ∈ a.pts, trim g w p ∧ (dest p).Nodup ∧ dest p ⊆ t.points ∧
      (dest p).length=a.count p ∧ ∀ q ∈ dest p, trim g z q ∧
        ∃ x, h.cell x ∧ g.adj x p ∧ g.adj x q := by
  classical
  obtain ⟨xs,i,j,k,l⟩ := trimmed g z w d f
  obtain ⟨ys,o,r,s,b⟩ := trimmed g w z d.symm t
  have choose (p : Nat) : ∃ qs : List Nat, p ∈ xs →
      qs.Nodup ∧ qs ⊆ ys ∧ ys.length≤qs.length+3 ∧
        ∀ q ∈ qs, ∃ x, h.cell x ∧ g.adj x p ∧ g.adj x q := by
    by_cases u : p ∈ xs
    · obtain ⟨qs,t'⟩ := perRow g h (L p (j u)) cw (k p u).1 ys o
        (fun q y => ⟨R q (r y),t.edge q (r y)⟩)
      exact ⟨qs,fun _ => t'⟩
    exact ⟨[],fun a => (u a).elim⟩
  let v (p : Nat) := Classical.choose (choose p)
  have spec (p : Nat) (u : p ∈ xs) := Classical.choose_spec (choose p) u
  refine ⟨⟨xs,fun p => (v p).length,l,?_⟩,v,i,j,?_⟩
  · intro p hp
    have hp' : ys.length≤(v p).length+3 := (spec p hp).2.2.1
    change t.points.length ≤ (v p).length+4
    omega
  · intro p hp
    obtain ⟨a,m,_,e⟩ := spec p hp
    exact ⟨k p hp,a,fun _ y => r (m y),rfl,fun q y => ⟨s q (m y),e q y⟩⟩
end Cross
end S898

#print axioms S898.table0
#print axioms S898.pairTable
#print axioms S898.rebateTable
#print axioms S898.unitOK
#print axioms S898.slice0
#print axioms S898.slice1
#print axioms S898.slice2
#print axioms S898.slice3
#print axioms S898.slice4
#print axioms S898.slice5
#print axioms S898.cellTable
#print axioms S898.Geometry.mixed
#print axioms S898.Geometry.threeFree
#print axioms S898.Geometry.matrix
#print axioms S898.Bip.size
#print axioms S898.Bip.join
#print axioms S898.Bip.combine
#print axioms S898.Bip.dual
#print axioms S898.Sum.billMono
#print axioms S898.Sum.rawPair
#print axioms S898.Sum.free
#print axioms S898.Sum.pair
#print axioms S898.Sum.pairs
#print axioms S898.Sum.worst
#print axioms S898.Sum.regroup
#print axioms S898.Sum.expand
#print axioms S898.Sum.zero
#print axioms S898.Sum.linear
#print axioms S898.Sum.plusList
#print axioms S898.Sum.flatList
#print axioms S898.Sum.doubleList
#print axioms S898.Sum.selfPrice
#print axioms S898.Sum.counted
#print axioms S898.Sum.cell
#print axioms S898.Sum.cells
#print axioms S898.Sum.funding
#print axioms S898.Sum.funded
#print axioms S898.Sum.capped
#print axioms S898.Sum.master
#print axioms S898.Flow.charge
#print axioms S898.Flow.sumLimit
#print axioms S898.Flow.round
#print axioms S898.Flow.slotBound
#print axioms S898.Flow.units
#print axioms S898.Flow.weights
#print axioms S898.Flow.marks
#print axioms S898.Flow.numLe
#print axioms S898.Flow.bonusSum
#print axioms S898.Flow.adjusted
#print axioms S898.Flow.guardWeights
#print axioms S898.Flow.guardLower
#print axioms S898.Flow.lower
#print axioms S898.Flow.projectEq
#print axioms S898.Flow.colBound
#print axioms S898.Flow.atMiddle
#print axioms S898.Flow.actual
#print axioms S898.Flow.monotone
#print axioms S898.Flow.constants
#print axioms S898.Flow.point
#print axioms S898.Flow.bottom
#print axioms S898.Flow.receiver
#print axioms S898.Flow.Ledger.gate
#print axioms S898.Flow.countAll
#print axioms S898.Flow.deletion
#print axioms S898.Flow.restricted
#print axioms S898.Flow.roundOne
#print axioms S898.Flow.unblocked
#print axioms S898.Flow.packing
#print axioms S898.Flow.direct
#print axioms S898.Flow.exactSurplus
#print axioms S898.bounds
#print axioms S898.residual
#print axioms S898.spread
#print axioms S898.labelCount
#print axioms S898.atLabel
#print axioms S898.loseOne
#print axioms S898.exclude
#print axioms S898.manyChoices
#print axioms S898.options
#print axioms S898.Cross.single
#print axioms S898.Cross.prune
#print axioms S898.Cross.trimmed
#print axioms S898.Cross.uniqueBridge
#print axioms S898.Cross.perRow
#print axioms S898.Cross.onlyTwo
#print axioms S898.Cross.charged
#print axioms S898.Cross.bill
#print axioms S898.Cross.otherBill
#print axioms S898.Cross.rows
#print axioms S898.Cross.rectangle
#print axioms S898.Cross.triple
#print axioms S898.Cross.pairCost
#print axioms S898.Cross.pairBill
#print axioms S898.Cross.onePair
#print axioms S898.Cross.reverse
#print axioms S898.Cross.identified
#print axioms S898.Cross.opposite
#print axioms S898.Cross.far
#print axioms S898.Cross.spare
#print axioms S898.Cross.globalCharge
#print axioms S898.Select.sizes
#print axioms S898.Select.extend
#print axioms S898.Select.remote
#print axioms S898.Stars.size
#print axioms S898.Stars.joint
#print axioms S898.Stars.high
#print axioms S898.lowArea
#print axioms S898.Cross.buildRows
