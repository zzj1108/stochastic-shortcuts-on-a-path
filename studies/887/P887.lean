import P886

set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
namespace S887

namespace Grid
abbrev Point := Nat × Nat
abbrev O : Point := (0,0)
structure Local where
  E : Point → Point → Prop
  sym : ∀ {u v}, E u v → E v u
  triangle : ∀ {u v w}, E u v → E u w → E v w → False
  unique : ∀ {x y u v}, x ≠ y → E x u → E u y → E x v → E v y → u=v
  forward : ∀ i j : Nat, i<5 → j<5 → E (i,j) (i+1,j+1)
  close : E O (5,5)
  -- Incident neighbours use each column at most once.
  inject : ∀ i j k, E O (i,k) → E O (j,k) → i=j
  off : ∀ i, ¬ E O (i,0)

theorem noInner (g : Local) (a b c : Nat) (A : g.E O (2,a))
    (B : g.E O (3,b)) (C : g.E O (4,c)) (ha : a<6) (hb : b<6) (hc : c<6) :
    False := by
  have e1 : g.E O (1,1) := g.forward 0 0 (by decide) (by decide)
  have e2 : g.E (1,1) (2,2) := g.forward 1 1 (by decide) (by decide)
  have e3 : g.E (2,2) (3,3) := g.forward 2 2 (by decide) (by decide)
  have e5 : g.E (4,4) (5,5) := g.forward 4 4 (by decide) (by decide)
  have na : a≠2 := by
    intro h
    subst a
    exact g.triangle e1 A e2
  have nb : b≠3 := by
    intro h
    subst b
    exact (by decide : (1,1) ≠ ((3,3) : Point))
      (g.unique (by decide : O ≠ ((2,2) : Point)) e1 e2 B (g.sym e3))
  have nc : c≠4 := by
    intro h
    subst c
    exact g.triangle C g.close e5
  have outside (i j : Nat) (r : 2≤i) (s : i≤4) (f : g.E O (i,j)) :
      j≠0 ∧ j≠1 ∧ j≠5 := by
    refine ⟨?_,?_,?_⟩
    · rintro rfl
      exact g.off i f
    · rintro rfl
      have := g.inject _ _ _ f e1
      omega
    · rintro rfl
      have := g.inject _ _ _ f g.close
      omega
  have ha' := outside 2 a (by decide) (by decide) A
  have hb' := outside 3 b (by decide) (by decide) B
  have hc' := outside 4 c (by decide) (by decide) C
  have ab : a≠b := by
    rintro rfl
    exact (by decide : (2:Nat)≠3) (g.inject _ _ _ A B)
  have bc : b≠c := by
    rintro rfl
    exact (by decide : (3:Nat)≠4) (g.inject _ _ _ B C)
  have ac : a≠c := by
    rintro rfl
    exact (by decide : (2:Nat)≠4) (g.inject _ _ _ A C)
  have cases : (a=3 ∧ b=4) ∨ (b=2 ∧ c=3) := by omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact g.triangle A B (g.forward 2 3 (by decide) (by decide))
  · exact g.triangle B C (g.forward 3 2 (by decide) (by decide))

theorem pack (xs ys : List Nat) (h : xs.Nodup) (s : xs ⊆ ys) :
    xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,tt⟩ := List.nodup_cons.mp h
    have mem : x ∈ ys := s (by simp)
    have sub : xs ⊆ ys.erase x := by
      intro y hy
      have ne : y≠x := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne ne).mpr (s (by simp [hy]))
    have z := ih _ tt sub
    rw [List.length_erase_of_mem mem] at z
    have pos : ys.length>0 := by cases ys <;> simp_all
    simp only [List.length_cons]
    omega

theorem cap (xs : List Nat) (h : xs.Nodup) (s : ∀ x ∈ xs, 6≤x ∧ x<56) :
    xs.length≤50 := by
  have sub : xs ⊆ List.range' 6 50 := by
    intro x hx
    have := s x hx
    exact List.mem_range'.mpr ⟨x-6,by omega,by omega⟩
  simpa using pack xs _ h sub

-- Choose arbitrary neighbours in the remaining three rows.
-- xs is the list of external columns used by single-cell partners.
theorem singles (g : Local) (a b c n : Nat) (A : g.E O (2,a)) (B : g.E O (3,b))
    (C : g.E O (4,c)) (ha : a<56) (hb : b<56) (hc : c<56)
    (xs : List Nat) (len : xs.length=2*n) (ne : xs.Nodup)
    (ext : ∀ x ∈ xs, 6≤x ∧ x<56)
    (used : ∀ x ∈ xs, ∃ i, 6≤i ∧ g.E O (i,x)) : n≤24 := by
  have leak : 6≤a ∨ 6≤b ∨ 6≤c := by
    have : ¬(a<6 ∧ b<6 ∧ c<6) := fun h => noInner g a b c A B C h.1 h.2.1 h.2.2
    omega
  have count (i j : Nat) (hi : i≤4) (hj : 6≤j) (top : j<56)
      (f : g.E O (i,j)) : n≤24 := by
    have fresh : j ∉ xs := by
      intro h
      obtain ⟨k,hk,e⟩ := used j h
      have := g.inject _ _ _ f e
      omega
    have upper := cap (j::xs) (List.nodup_cons.mpr ⟨fresh,ne⟩)
      (List.forall_mem_cons.mpr ⟨⟨hj,top⟩,ext⟩)
    simp only [List.length_cons] at upper
    omega
  rcases leak with u|u|u
  · exact count 2 a (by decide) u ha A
  · exact count 3 b (by decide) u hb B
  · exact count 4 c (by decide) u hc C

def one (n : Nat) := if n=1 then 1 else 0
theorem dedup (ls : List Nat) (pos : ∀ k ∈ ls, 0<k) :
    2*ls.length≤ls.sum+(ls.map one).sum := by
  induction ls with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp pos
    have := ih t
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    unfold one at *
    split <;> omega

theorem fan (ls : List Nat) (pos : ∀ k ∈ ls, 0<k) (m : Nat)
    (size : m=36 ∨ m≤30)
    (load : ls.sum≤25*m) (leak : m=36 → (ls.map one).sum≤24*m) :
    ls.length≤882 := by
  have := dedup ls pos
  have u : (ls.map one).sum≤ls.sum := by
    clear this load leak pos
    induction ls with
    | nil => decide
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons]
      have q : one x ≤ x := by unfold one; split <;> omega
      omega
  omega
end Grid


namespace Shared
def need (n h : Nat) := 2*h-n
-- h common labels have h outgoing steps. At most n-h land outside.
theorem internal (n h out both : Nat) (le : h≤n) (split : both+out=h)
    (room : out≤n-h) : need n h≤both := by
  unfold need
  omega

-- A bound on reuse at one fixed central cell on a single axis.
theorem slots (n : Nat) (slots : List Nat) (nd : slots.Nodup)
    (lim : ∀ x ∈ slots, 3≤x ∧ x<n) : slots.length≤n-3 := by
  have sub : slots ⊆ List.range' 3 (n-3) := by
    intro x hx
    have := lim x hx
    exact List.mem_range'.mpr ⟨x-3,by omega,by omega⟩
  simpa using Grid.pack _ _ nd sub

theorem mate (n r : Nat) (le : n≤6) (cost : 2*r+1≤n) :
    r≤2 ∧ (n≤4 → r≤1) := by omega

structure Hit where
  x : Fin 5
  y : Fin 5
def h (s : Hit) := s.x.val+1
def k (s : Hit) := s.y.val+1
def size (s : Hit) := h s*k s
def r (s : Hit) := 2*need 6 (h s)*k s
def c (s : Hit) := 2*need 6 (k s)*h s
def large (s : Hit) := if 10≤size s then 1 else 0
def left (s : Hit) := if 13≤size s ∧ k s≤3 then 1 else 0
def right (s : Hit) := if 13≤size s ∧ h s≤3 then 1 else 0
def middle (s : Hit) := if 13≤size s ∧ 4≤h s ∧ 4≤k s then 1 else 0
def heavy (s : Hit) := if 13≤size s then 1 else 0
theorem cut (s : Hit) :
    12*large s ≤ r s+c s ∧ 24*left s+16*middle s≤r s ∧
    24*right s+16*middle s≤c s ∧ heavy s=left s+right s+middle s := by
  have t : ∀ x y : Fin 5, let u := Hit.mk x y
                          12*large u ≤ r u+c u ∧ 24*left u+16*middle u≤r u ∧
                          24*right u+16*middle u≤c u ∧ heavy u=left u+right u+middle u := by decide
  exact t s.x s.y

def total (ls : List Hit) (f : Hit → Nat) := (ls.map f).sum
theorem sumCut (ls : List Hit) :
    12*total ls large ≤ total ls r+total ls c ∧
    24*total ls left+16*total ls middle≤total ls r ∧
    24*total ls right+16*total ls middle≤total ls c ∧
    total ls heavy=total ls left+total ls right+total ls middle := by
  induction ls with
  | nil => decide
  | cons s ls ih =>
    have := cut s
    simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at *
    omega

theorem limits (ls : List Hit) (row : total ls r≤108) (col : total ls c≤108) :
    total ls large≤18 ∧ total ls heavy≤8 := by
  have := sumCut ls
  by_cases e : total ls middle=0 <;> omega

structure Site where
  g : Grid.Local
  a : Nat
  b : Nat
  c : Nat
  n : Nat
  A : g.E Grid.O (2,a)
  B : g.E Grid.O (3,b)
  C : g.E Grid.O (4,c)
  ha : a<56
  hb : b<56
  hc : c<56
  xs : List Nat
  len : xs.length=2*n
  ne : xs.Nodup
  ext : ∀ x ∈ xs, 6≤x ∧ x<56
  used : ∀ x ∈ xs, ∃ i, 6≤i ∧ g.E Grid.O (i,x)

theorem siteSum (ss : List Site) : (ss.map Site.n).sum≤24*ss.length := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    have := Grid.singles s.g s.a s.b s.c s.n s.A s.B s.C s.ha s.hb s.hc
      s.xs s.len s.ne s.ext s.used
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add]
    omega

structure Fan where
  ls : List Hit
  row : total ls r≤108
  col : total ls c≤108
  area : Nat
  pos : 0<area
  shape : area=36 ∨ area≤30
  load : total ls size ≤ 25*area
  charts : area=36 → ∃ ss : List Site,
    ss.length=36 ∧ (ls.map (fun t => Grid.one (size t))).sum=(ss.map Site.n).sum

theorem ceiling (f : Fan) : f.ls.length≤882 := by
  have ok : ∀ k ∈ f.ls.map size, 0<k := by
    intro k h
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have leak : f.area=36 → ((f.ls.map size).map Grid.one).sum≤24*f.area := by
    intro eq
    obtain ⟨ss,l,d⟩ := f.charts eq
    have q := siteSum ss
    rw [List.map_map]
    change (f.ls.map (fun t => Grid.one (size t))).sum≤24*f.area
    omega
  simpa only [List.length_map] using Grid.fan _ ok f.area f.shape f.load leak

def mass (f : Fan) := f.area*f.ls.length
def strong (f : Fan) := 41≤f.ls.length ∧ f.ls.length≤882 ∧
  23+total f.ls large≤f.ls.length ∧ 33+total f.ls heavy≤f.ls.length

theorem witness (fs : List Fan) (gt : 40*(fs.map Fan.area).sum < (fs.map mass).sum) :
    ∃ f ∈ fs, strong f := by
  induction fs with
  | nil => simp at gt
  | cons f fs ih =>
    by_cases big : 41≤f.ls.length
    · have := limits f.ls f.row f.col
      exact ⟨f,by simp,big,ceiling f,by omega,by omega⟩
    · have q := Nat.mul_le_mul_left f.area (show f.ls.length≤40 by omega)
      rw [Nat.mul_comm f.area 40] at q
      simp only [List.map_cons,List.sum_cons,Nat.mul_add,mass] at gt
      obtain ⟨t,mem,ok⟩ := ih (by omega)
      exact ⟨t,by simp [mem],ok⟩
end Shared


namespace Price
-- i = 0,...,5 corresponds to 35,45,46,55,56,66 in that order.
abbrev Idx := Fin 6
def a (i : Idx) : Nat := if i.val=0 then 3 else if i.val≤2 then 4 else if i.val≤4 then 5 else 6
def b (i : Idx) : Nat := if i.val=0 ∨ i.val=1 ∨ i.val=3 then 5 else 6
def row (j : Idx) (f : Bool) := if f then b j else a j
def col (j : Idx) (f : Bool) := if f then a j else b j
def area (i : Idx) := a i * b i
def d (i : Idx) := if i.val=0 then 3 else 2
-- false pays for sum of areas times degrees, true for number of pairs.
def weight (p : Bool) (i : Idx) : Nat :=
  if p then (if i.val=0 then 30 else 16)
  else if i.val=0 then 23 else if i.val≤2 then 15 else 16
def slot (p : Bool) (n : Nat) : Nat :=
  if p then (if n=5 then 15 else if n=6 then 6 else 0)
  else if n=6 then 7 else 8
def same (p : Bool) (n : Nat) : Nat :=
  if p then (if n=6 then 4 else 0)
  else if n=5 then 7 else if n=6 then 2 else 0
def budget (p : Bool) (n : Nat) := slot p n*(n-3)+same p n
def reserve (p : Bool) (i : Idx) := budget p (a i)+budget p (b i)
def inside (n h : Nat) := 2*h-n
def legal (n m h : Nat) : Bool :=
  h≤n && h≤m && 2*(inside n h+inside m h)≤h*(h-1)
def equalAxis (n m h : Nat) : Bool := n==h && m==h

-- Internal edges of the second order spend slots in the first support.
def fee (p : Bool) (n m h : Nat) :=
  2*(slot p n * inside m h + slot p m * inside n h) +
  (if equalAxis n m h then 2*same p n*h else 0)

def target (p : Bool) (i j : Idx) := if p then 288 else 4*(area i+area j)
def different (i j : Idx) (f : Bool) (h k : Nat) :=
  !(equalAxis (a i) (row j f) h || equalAxis (b i) (col j f) k)
def bill (p : Bool) (i j : Idx) (f : Bool) (h k : Nat) :=
  fee p (a i) (row j f) h*k + fee p (b i) (col j f) k*h
def income (p : Bool) (i j : Idx) (f : Bool) (h k : Nat) :=
  if different i j f h k then target p i j else 0

def test (i j : Idx) (f : Bool) (x y : Idx) (p : Bool) : Bool :=
  let h := x.val+1
  let k := y.val+1
  !(legal (a i) (row j f) h && legal (b i) (col j f) k) ||
    (weight p i+weight p j)*h*k ≤ bill p i j f h k+income p i j f h k

theorem tables : ∀ i j : Idx, ∀ f : Bool, ∀ x y : Idx, ∀ p : Bool, test i j f x y p = true := by
  decide

def baseCharge (p : Bool) (i : Idx) (m : Nat) := weight p i*(m-1)
def lhs (p : Bool) (i : Idx) := if p then 171*d i else 100*d i+161
def rebate (p : Bool) : Nat := if p then 2730 else 2800
theorem lines : ∀ i : Idx, ∀ m : Fin 27, ∀ p : Bool,
    m.val*(lhs p i+reserve p i) ≤ m.val*baseCharge p i m.val+rebate p := by decide
end Price


namespace Ledger
open Price
structure Pair where
  i : Idx
  j : Idx
  flip : Bool
  x : Idx
  y : Idx
  ok1 : legal (a i) (row j flip) (x.val+1) = true
  ok2 : legal (b i) (col j flip) (y.val+1) = true
def claim (p : Bool) (t : Pair) :=
  (weight p t.i+weight p t.j)*(t.x.val+1)*(t.y.val+1)
def charge (p : Bool) (t : Pair) :=
  bill p t.i t.j t.flip (t.x.val+1) (t.y.val+1)
def credit (p : Bool) (t : Pair) :=
  income p t.i t.j t.flip (t.x.val+1) (t.y.val+1)
def flag (t : Pair) : Nat :=
  if different t.i t.j t.flip (t.x.val+1) (t.y.val+1) then 1 else 0

theorem pairBound (t : Pair) (p : Bool) : claim p t ≤ charge p t + credit p t := by
  have := tables t.i t.j t.flip t.x t.y p
  simpa [test,t.ok1,t.ok2,claim,charge,credit] using this

theorem pairs (ts : List Pair) (p : Bool) :
    (ts.map (claim p)).sum ≤ (ts.map (charge p)).sum + (ts.map (credit p)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have := pairBound t p
    simp only [List.map_cons,List.sum_cons]
    omega

theorem counts (ts : List Pair) :
    (ts.map (credit true)).sum = 288*(ts.map flag).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have step : credit true t = 288*flag t := by
      unfold credit income flag target
      split <;> simp
    simp only [List.map_cons,List.sum_cons,step,ih,Nat.mul_add]

structure Cell where
  ids : List Idx
  bounded : ids.length≤26

def need (c : Cell) := (c.ids.map d).sum
def cap (p : Bool) (c : Cell) := (c.ids.map (reserve p)).sum
def ask (p : Bool) (c : Cell) := (c.ids.map (fun i => baseCharge p i c.ids.length)).sum
def use (p : Bool) (c : Cell) := if p then 171*need c else 100*need c+161*c.ids.length

theorem part (m : Fin 27) (is : List Idx) (p : Bool) :
    m.val*((is.map (lhs p)).sum+(is.map (reserve p)).sum) ≤
      m.val*(is.map (fun i => baseCharge p i m.val)).sum+is.length*rebate p := by
  induction is with
  | nil => simp
  | cons i is ih =>
    have z := lines i m p
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,
      Nat.add_mul,Nat.one_mul] at *
    omega

theorem convert (is : List Idx) (p : Bool) :
    (is.map (lhs p)).sum =
      if p then 171*(is.map d).sum else 100*(is.map d).sum+161*is.length := by
  induction is with
  | nil => cases p <;> decide
  | cons i is ih =>
    cases p <;> simp [lhs] at ih ⊢ <;> omega

theorem cellBound (c : Cell) (p : Bool) :
    use p c+cap p c ≤ ask p c+rebate p := by
  by_cases h : 0<c.ids.length
  · have l := part ⟨c.ids.length,by have := c.bounded; omega⟩ c.ids p
    rw [convert] at l
    apply Nat.le_of_mul_le_mul_left _ h
    rw [Nat.mul_add c.ids.length (ask p c)]
    exact l
  · have e : c.ids=[] := List.length_eq_zero_iff.mp (by omega)
    cases p <;> simp [use,need,cap,ask,e]

def areaSum (cs : List Cell) := (cs.map (fun c => c.ids.length)).sum
def demand (cs : List Cell) := (cs.map need).sum

theorem cells (cs : List Cell) (p : Bool) :
    (cs.map (use p)).sum + (cs.map (cap p)).sum ≤
    (cs.map (ask p)).sum + rebate p*cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have := cellBound c p
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem splitUse (cs : List Cell) :
    (cs.map (use true)).sum=171*demand cs ∧
    (cs.map (use false)).sum=100*demand cs+161*areaSum cs := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons,areaSum,demand,List.length_cons,Nat.mul_add] at *
    have s : use true c = 171*need c := rfl
    have t : use false c = 100*need c+161*c.ids.length := rfl
    omega

-- For each cell, rectangle and axis, actual internal steps use distinct
-- labels. Renumber the current label and the two neighbours as 0,1,2.
structure Place where
  n : Nat
  top : n≤6
  labels : List Nat
  nd : labels.Nodup
  lim : ∀ x ∈ labels, 3≤x ∧ x<n
  mates : Nat
  neighbour : 2*(mates+1)+1≤n

def pay (p : Bool) (u : Place) :=
  slot p u.n*u.labels.length + same p u.n*u.mates
def allow (p : Bool) (u : Place) := budget p u.n

theorem atPlace (p : Bool) (u : Place) : pay p u≤allow p u := by
  have la := Shared.slots _ _ u.nd u.lim
  have nb := Shared.mate _ _ u.top u.neighbour
  have h := Nat.mul_le_mul_left (slot p u.n) la
  have q := Nat.mul_le_mul_left (same p u.n) (show u.mates≤1 by omega)
  rw [Nat.mul_one] at q
  exact Nat.add_le_add h q

theorem allPlaces (p : Bool) (ps : List Place) :
    (ps.map (pay p)).sum ≤ (ps.map (allow p)).sum := by
  induction ps with
  | nil => simp
  | cons x xs ih =>
    have := atPlace p x
    simp only [List.map_cons,List.sum_cons]
    omega

structure Match (cs : List Cell) (ts : List Pair) : Prop where
  grouping : ∀ p, (cs.map (ask p)).sum=(ts.map (claim p)).sum
  layout : ∃ ps : List Place, ∀ p,
    (ts.map (charge p)).sum ≤ (ps.map (pay p)).sum ∧
    (ps.map (allow p)).sum = (cs.map (cap p)).sum

theorem slotLimit (cs : List Cell) (ts : List Pair) (m : Match cs ts) (p : Bool) :
    (ts.map (charge p)).sum ≤ (cs.map (cap p)).sum := by
  obtain ⟨ps,e⟩ := m.layout
  rw [← (e p).2]
  exact Nat.le_trans (e p).1 (allPlaces p ps)

theorem priceBound (cs : List Cell) (ts : List Pair) (m : Match cs ts) (p : Bool) :
    (cs.map (use p)).sum ≤ (ts.map (credit p)).sum+rebate p*cs.length := by
  have := m.grouping p
  have := slotLimit _ _ m p
  have := pairs ts p
  have := cells cs p
  omega

theorem doubleCount (cs : List Cell) (ts : List Pair) (m : Match cs ts) :
    100*demand cs+161*areaSum cs ≤ (ts.map (credit false)).sum+2800*cs.length ∧
    171*demand cs ≤ 288*(ts.map flag).sum + 2730*cs.length := by
  have l := priceBound cs ts m false
  have r := priceBound cs ts m true
  have := counts ts
  have := splitUse cs
  simp only [rebate,Bool.false_eq_true,↓reduceIte] at l r
  omega
end Ledger


namespace Main
open Ledger Shared
abbrev C : Nat := 290472000
structure Data where
  s : S886.Global.Inventory
  cs : List Cell
  ts : List Pair
  fs : List Fan
  cells : cs.length=C
  decomp : demand cs=S886.Rect.D s.r
  area : areaSum cs=S886.Rect.area s.r
  account : Match cs ts
  regroup : (ts.map (credit false)).sum=4*(fs.map mass).sum
  cover : (fs.map Fan.area).sum=areaSum cs

def Y (x : Data) := (x.ts.map flag).sum
def H (x : Data) := (x.fs.map mass).sum
def A (x : Data) := areaSum x.cs
def D (x : Data) := demand x.cs

theorem primary (x : Data) :
    100*D x+161*A x≤4*H x+2800*C ∧ 171*D x≤288*Y x+2730*C := by
  have := doubleCount x.cs x.ts x.account
  rw [x.regroup,x.cells] at this
  exact this

theorem allLengths (x : Data) (n : x.s.N=2662660000) :
    171*(95855760000+S886.Global.excess x.s) ≤
    6*(288*Y x+2730*C)+171*(16*x.s.R+54*S886.Global.L x.s) := by
  have u := (primary x).2
  unfold D at u
  rw [x.decomp] at u
  have := S886.Global.mainBound x.s
  omega

theorem gate (x : Data) (n : x.s.N=2662660000) (l : S886.Global.L x.s=871416000) :
    48799296000≤6*D x+16*x.s.R ∧ D x≤3*A x := by
  have := S886.Global.tall x.s n l
  have := S886.Rect.weights x.s.r
  unfold D A
  rw [x.decomp,x.area]
  omega

theorem threshold (x : Data) (n : x.s.N=2662660000) (l : S886.Global.L x.s=871416000) :
    24907974000≤12*Y x+19*x.s.R ∧
    (x.s.R=0 → 2075664500≤Y x) ∧
    (x.s.R≤10132744 → 40*A x<H x) := by
  have := gate x n l
  have b := primary x
  unfold C at b
  omega

theorem partners (x : Data) (n : x.s.N=2662660000) (l : S886.Global.L x.s=871416000)
    (r : x.s.R≤10132744) :
    ∃ f ∈ x.fs, 41≤f.ls.length ∧ f.ls.length≤882 ∧
      23+total f.ls large≤f.ls.length ∧ 33+total f.ls heavy≤f.ls.length := by
  have q := (threshold x n l).2.2 r
  apply witness
  rw [x.cover]
  exact q

def expense (x : Data) := 16*x.s.R+54*S886.Global.L x.s
def saving (x : Data) := 54*871416000+S886.Global.excess x.s

theorem trade (x : Data) (n : x.s.N=2662660000) :
    4116*C+57*saving x ≤ 576*Y x+57*expense x ∧
    (40*A x≥H x → 168*C+301*saving x ≤ 301*expense x) := by
  have a := primary x
  have b := S886.Global.mainBound x.s
  have c := S886.Rect.weights x.s.r
  unfold D A at *
  rw [x.decomp,x.area] at a
  rw [x.area]
  unfold C at *
  unfold saving expense
  omega

theorem robust (x : Data) (n : x.s.N=2662660000)
    (h : expense x≤saving x+162123906) :
    ∃ f ∈ x.fs, strong f := by
  have g := (trade x n).2
  unfold C at g
  apply witness
  rw [x.cover]
  change 40*A x<H x
  omega

theorem exceptions (x : Data) (n : x.s.N=2662660000)
    (r : x.s.R=0) (bad : Nat) (few : bad≤11547)
    (l : S886.Global.L x.s≤871416000+260*bad) :
    ∃ f ∈ x.fs, strong f := by
  apply robust x n
  unfold expense saving
  omega

def chosen (f : Fan) := if 41≤f.ls.length then 1 else 0
theorem contribution (f : Fan) : mass f ≤ 40*f.area+30312*chosen f := by
  unfold chosen mass
  have s := f.shape
  split
  · have q := Nat.mul_le_mul_left f.area (ceiling f)
    omega
  · have q := Nat.mul_le_mul_left f.area (show f.ls.length≤40 by omega)
    rw [Nat.mul_comm f.area 40] at q
    omega

theorem contributions (fs : List Fan) :
    (fs.map mass).sum ≤ 40*(fs.map Fan.area).sum+30312*(fs.map chosen).sum := by
  induction fs with
  | nil => decide
  | cons f fs ih =>
    have := contribution f
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    omega

theorem many (x : Data) (n : x.s.N=2662660000)
    (l : S886.Global.L x.s=871416000) (r : x.s.R=0) :
    22360≤(x.fs.map chosen).sum := by
  have := gate x n l
  have b := (primary x).1
  have e := contributions x.fs
  rw [x.cover] at e
  unfold C at b
  change H x ≤ 40*A x+30312*(x.fs.map chosen).sum at e
  omega
end Main

end S887

#print axioms S887.Grid.noInner
#print axioms S887.Grid.pack
#print axioms S887.Grid.cap
#print axioms S887.Grid.singles
#print axioms S887.Grid.dedup
#print axioms S887.Grid.fan
#print axioms S887.Shared.internal
#print axioms S887.Shared.slots
#print axioms S887.Shared.mate
#print axioms S887.Shared.cut
#print axioms S887.Shared.sumCut
#print axioms S887.Shared.limits
#print axioms S887.Shared.siteSum
#print axioms S887.Shared.ceiling
#print axioms S887.Shared.witness
#print axioms S887.Price.tables
#print axioms S887.Price.lines
#print axioms S887.Ledger.pairBound
#print axioms S887.Ledger.pairs
#print axioms S887.Ledger.counts
#print axioms S887.Ledger.part
#print axioms S887.Ledger.convert
#print axioms S887.Ledger.cellBound
#print axioms S887.Ledger.cells
#print axioms S887.Ledger.splitUse
#print axioms S887.Ledger.atPlace
#print axioms S887.Ledger.allPlaces
#print axioms S887.Ledger.slotLimit
#print axioms S887.Ledger.priceBound
#print axioms S887.Ledger.doubleCount
#print axioms S887.Main.primary
#print axioms S887.Main.allLengths
#print axioms S887.Main.gate
#print axioms S887.Main.threshold
#print axioms S887.Main.partners
#print axioms S887.Main.trade
#print axioms S887.Main.robust
#print axioms S887.Main.exceptions
#print axioms S887.Main.contribution
#print axioms S887.Main.contributions
#print axioms S887.Main.many
