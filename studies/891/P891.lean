import Std
set_option maxHeartbeats 72000000
set_option maxRecDepth 50000
namespace S891

-- The schemes A, B and C are 0, 1, 2. The seventh cut tests edge density.
abbrev Kind := Fin 6
abbrev Scheme := Fin 3
abbrev Cut := Fin 7
def scheme (t : Cut) : Scheme := if t.val<4 then 0 else if t.val<6 then 1 else 2
structure Entry where
  w : Nat
  p : Nat
  r : Nat
  q : Nat
  s : Nat
  T : Nat

structure Limit where
  b : Nat
  rate : Nat
  rebate : Nat
  U : Nat
  population : Nat
  stars : Nat
  bases : Nat
  periods : Nat

def param (t : Cut) : Limit := match t.val with
  | 0 => ⟨40, 3180, 81120, 79997, 10048527, 239251, 4396, 271310203⟩
  | 1 => ⟨41, 3264, 84864, 81536, 8068667, 187644, 3563, 217853999⟩
  | 2 => ⟨42, 3300, 87360, 83018, 6162136, 140049, 2746, 166377656⟩
  | 3 => ⟨43, 3240, 87360, 84555, 4184849, 92997, 1883, 112990921⟩
  | 4 => ⟨44, 1484, 40768, 86151, 2131662, 46341, 969, 57554859⟩
  | 5 => ⟨45, 1458, 40768, 87687, 155662, 3312, 72, 4202859⟩
  | _ => ⟨36, 3482, 95760, 86244, 2012021, 0, 915, 54324562⟩

def entry (p : Scheme) (i : Kind) : Entry := match p.val with
  | 0 => match i.val with
    | 0 => ⟨600, 30, 300, 0, 0, 1200⟩
    | 1 => ⟨315, 300, 300, 0, 0, 1260⟩
    | 2 => ⟨525, 270, 200, 0, 125, 3030⟩
    | 3 => ⟨295, 300, 300, 0, 0, 1180⟩
    | 4 => ⟨430, 225, 170, 0, 90, 2850⟩
    | _ => ⟨520, 140, 140, 240, 240, 4320⟩
  | 1 => match i.val with
    | 0 => ⟨257, 12, 129, 0, 0, 514⟩
    | 1 => ⟨133, 129, 129, 0, 0, 532⟩
    | 2 => ⟨223, 114, 86, 0, 51, 1290⟩
    | 3 => ⟨123, 129, 129, 0, 0, 492⟩
    | 4 => ⟨179, 97, 73, 0, 33, 1180⟩
    | _ => ⟨224, 60, 60, 104, 104, 1872⟩
  | _ => match i.val with
    | 0 => ⟨1330, 0, 665, 0, 0, 3960⟩
    | 1 => ⟨612, 0, 306, 0, 0, 3960⟩
    | 2 => ⟨566, 384, 288, 0, 0, 3960⟩
    | 3 => ⟨531, 266, 266, 0, 0, 3960⟩
    | 4 => ⟨483, 328, 248, 0, 0, 3960⟩
    | _ => ⟨440, 270, 270, 0, 0, 3960⟩


def a (i : Kind) : Nat := if i.val=0 then 3 else if i.val≤2 then 4 else if i.val≤4 then 5 else 6
def b (i : Kind) : Nat := if i.val=0 ∨ i.val=1 ∨ i.val=3 then 5 else 6
def area (i : Kind) := a i * b i
def density (i : Kind) := if i.val=0 then 3 else 2
def rho (p : Scheme) := if p.val=0 then 20 else if p.val=1 then 8 else 0
def tau (p : Scheme) := if p.val=0 then 30 else if p.val=1 then 12 else 0
def gamma (p : Scheme) := (entry p 5).p

structure Axis where
  n : Nat
  slot : Nat
  equalFee : Nat

def axis (p : Scheme) (i : Kind) (f : Bool) : Axis :=
  let v := entry p i
  if f then ⟨b i,v.r,v.s⟩ else ⟨a i,v.p,v.q⟩
def inside (n h : Nat) := 2*h-n
def legal (n m h : Nat) : Bool :=
  h≤n && h≤m && 2*(inside n h+inside m h)≤h*(h-1)
def same (n m h : Nat) : Bool := n==h && m==h
def copy (n h : Nat) : Nat := if n=6 ∧ h=3 then h else 0
def axisBill (u v : Axis) (h : Nat) :=
  2*(u.slot*inside v.n h + v.slot*inside u.n h) +
  (if same u.n v.n h then h*(u.equalFee+v.equalFee) else 0)
def bonus (i j : Kind) (h k : Nat) : Bool :=
  ((i.val==0 && j.val==5) || (i.val==5 && j.val==0)) && h==3 && k==3
def paired (i j : Kind) (f : Bool) (h k : Nat) : Bool :=
  !(same (a i) (if f then b j else a j) h || same (b i) (if f then a j else b j) k)
def request (p : Scheme) (i j : Kind) (h k : Nat) :=
  ((entry p i).w+(entry p j).w)*h*k
def seats (i j : Kind) (f : Bool) (h k : Nat) :=
  (copy (a i) h + copy (if f then b j else a j) h)*k +
  (copy (b i) k + copy (if f then a j else b j) k)*h
def standard (p : Scheme) (i j : Kind) (f : Bool) (h k : Nat) :=
  axisBill (axis p i false) (axis p j f) h*k +
  axisBill (axis p i true) (axis p j (!f)) k*h +
  (if bonus i j h k then 6*gamma p else 0)
def credit (p : Scheme) (i j : Kind) (f : Bool) (h k : Nat) :=
  if paired i j f h k then (entry p i).T+(entry p j).T else 0
def admissible (i j : Kind) (f : Bool) (h k : Nat) : Bool :=
  legal (a i) (if f then b j else a j) h && legal (b i) (if f then a j else b j) k
def checkPair (p : Scheme) (i j : Kind) (f : Bool) (x y : Kind) : Bool :=
  let h := x.val+1
  let k := y.val+1
  !admissible i j f h k ||
    request p i j h k ≤ standard p i j f h k + rho p*seats i j f h k + credit p i j f h k

theorem pairTable : ∀ p : Scheme, ∀ i j : Kind, ∀ f : Bool, ∀ x y : Kind,
    checkPair p i j f x y = true := by decide

theorem constants : ∀ p : Scheme, 2*tau p=3*rho p ∧
    gamma p+tau p≤(entry p 0).r ∧ gamma p=(entry p 5).r ∧
    ∀ i : Kind, tau p≤(entry p i).p ∧ tau p≤(entry p i).r := by decide

-- Take the more expensive option per axis, using no repetition flag in the data.
def axisMax (p : Scheme) (u : Axis) (m : Nat) :=
  (u.n-3)*u.slot + max u.equalFee (if u.n=6 then (m-1)*rho p else 0)
def allowance (p : Scheme) (i : Kind) (m : Nat) :=
  axisMax p (axis p i false) m + axisMax p (axis p i true) m
def unit (p : Scheme) (i : Kind) := 1800*(entry p i).T / area i
def left (t : Cut) (i : Kind) (m : Nat) :=
  1800*((param t).rate*density i + allowance (scheme t) i m) + (param t).b*unit (scheme t) i
def ask (p : Scheme) (i : Kind) (m : Nat) := (m-1)*(entry p i).w

theorem unitOK : ∀ p : Scheme, ∀ i : Kind,
    unit p i*area i=1800*(entry p i).T ∧ area i*density i≤72 ∧ density i≤3 := by decide

theorem cellTable : ∀ t : Cut, ∀ i : Kind, ∀ m : Fin 27,
    m.val*left t i m.val ≤ 1800*(m.val*ask (scheme t) i m.val+(param t).rebate) := by decide

theorem limits : ∀ t : Cut, 0<(param t).rate ∧
    (param t).rate*(param t).U ≤ 3136*(param t).rebate ∧
    3136*(param t).rebate < (param t).rate*((param t).U+1) := by decide

namespace Geometry
-- Normal form of the three shared columns. The edge with gap one
-- starts at column 0. The next gap has length two.
theorem shortPaths {V : Type} (adj : V → V → Prop) (cell : Nat → Nat → V)
    (sym : ∀ x y, adj x y → adj y x)
    (rows : ∀ r s i j, cell r i=cell s j → r=s)
    (tri : ∀ u v w, adj u v → adj v w → adj u w → False)
    (sq : ∀ u v w z, u≠w → adj u v → adj v w → adj u z → adj z w → v=z)
    (diag : ∀ r c, r<6 → c<6 → adj (cell r c) (cell ((r+1)%6) ((c+1)%6)))
    (t u j : Nat) (order : (t=2 ∧ u=4) ∨ (t=4 ∧ u=2))
    (first : adj (cell 0 0) (cell 2 t))
    (next : adj (cell 0 t) (cell 2 j))
    (last : adj (cell 2 j) (cell 4 u)) : False := by
  rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact tri _ _ _ (diag 0 0 (by decide) (by decide)) (diag 1 1 (by decide) (by decide)) first
  · have ne : cell 0 4≠cell 4 2 := fun h => (by decide : (0:Nat)≠4) (rows _ _ _ _ h)
    have a : adj (cell 0 4) (cell 5 3) := sym _ _ (diag 5 3 (by decide) (by decide))
    have b' : adj (cell 5 3) (cell 4 2) := sym _ _ (diag 4 2 (by decide) (by decide))
    exact (by decide : (2:Nat)≠5) (rows _ _ _ _ (sq _ _ _ _ ne next last a b'))

theorem gaps (x y z : Nat) (hx : x=1) (hy : 2≤y) (hz : 2≤z)
    (tot : x+y+z=5) : y=2 ∧ z=2 := by omega

-- A degree-four union on six labels omits a matching.
-- Among three chosen labels at most one of their edges can be absent.
theorem induced (a b c : Nat) (ab : 1≤a+b) (bc : 1≤b+c) (ac : 1≤a+c) :
    2≤a+b+c := by omega

theorem extra (p : Scheme) (e5 e6 : Nat) (lo : 1≤e5) (avoid : ¬(e5=1 ∧ e6=0)) :
    gamma p + gamma p + tau p*e6 ≤ gamma p*e5 + (entry p 0).r*e6 := by
  have h := (constants p).2.1
  have hp := Nat.mul_le_mul_right e6 h
  rw [Nat.add_mul] at hp
  have n : 2≤e5+e6 := by omega
  have k := Nat.mul_le_mul_left (gamma p) n
  rw [Nat.mul_add,Nat.mul_two] at k
  omega

-- Group one or two six-label senders along a transverse line and one
-- recipient meeting them on three labels. ends counts both ends of
-- each sender step induced on the triple.
structure Group where
  double : Bool
  ends : Nat
  unionBound : double=true → 4≤ends
def units (g : Group) : Nat := if g.double then 6 else 3
def singles (g : Group) : Nat := if g.double then 0 else 3

theorem groupBound (g : Group) (p : Scheme) :
    rho p*units g ≤ tau p*g.ends + rho p*singles g := by
  unfold singles units
  split
  · next h =>
      have l := Nat.mul_le_mul_left (tau p) (g.unionBound h)
      have := (constants p).1
      omega
  · omega

def tot {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum

theorem groups (gs : List Group) (p : Scheme) :
    rho p*tot gs units ≤ tau p*tot gs Group.ends + rho p*tot gs singles := by
  induction gs with
  | nil => simp [tot]
  | cons g gs ih =>
    have z := groupBound g p
    simp only [tot,List.map_cons,List.sum_cons,Nat.mul_add] at *
    omega

def quota (u : Axis) (m : Nat) (repeatSet : Bool) : Nat :=
  if u.n=6 ∧ repeatSet=false then m-1 else 0
def paid (u : Axis) (repeatSet : Bool) : Nat :=
  (u.n-3)*u.slot + if repeatSet then u.equalFee else 0

theorem axisBound (p : Scheme) (u : Axis) (m : Nat) (r : Bool) :
    paid u r + rho p*quota u m r ≤ axisMax p u m := by
  unfold paid quota axisMax
  cases r <;> by_cases h : u.n=6 <;> simp [h,Nat.mul_comm] <;> omega
end Geometry

namespace Sum
open Geometry
structure Pair where
  i : Kind
  j : Kind
  flip : Bool
  x : Kind
  y : Kind
  legal : admissible i j flip (x.val+1) (y.val+1) = true

def req (p : Scheme) (v : Pair) := request p v.i v.j (v.x.val+1) (v.y.val+1)
def basic (p : Scheme) (v : Pair) := standard p v.i v.j v.flip (v.x.val+1) (v.y.val+1)
def copies (v : Pair) := seats v.i v.j v.flip (v.x.val+1) (v.y.val+1)
def gain (p : Scheme) (v : Pair) := credit p v.i v.j v.flip (v.x.val+1) (v.y.val+1)

theorem pairs (p : Scheme) (vs : List Pair) :
    tot vs (req p) ≤ tot vs (basic p) + rho p*tot vs copies + tot vs (gain p) := by
  induction vs with
  | nil => simp [tot]
  | cons v vs ih =>
    have h : req p v ≤ basic p v+rho p*copies v+gain p v := by
      have := pairTable p v.i v.j v.flip v.x v.y
      simpa [checkPair,v.legal,req,basic,copies,gain] using this
    simp only [tot,List.map_cons,List.sum_cons,Nat.mul_add] at *
    omega

structure Occ where
  i : Kind
  rowDup : Bool
  colDup : Bool
structure Cell where
  xs : List Occ
  size : xs.length≤26

def capa (p : Scheme) (x : Occ) := paid (axis p x.i false) x.rowDup + paid (axis p x.i true) x.colDup
def room (p : Scheme) (m : Nat) (x : Occ) :=
  quota (axis p x.i false) m x.rowDup + quota (axis p x.i true) m x.colDup
def fee (p : Scheme) (c : Cell) := tot c.xs (capa p)
def free (p : Scheme) (c : Cell) := tot c.xs (room p c.xs.length)
def load (p : Scheme) (c : Cell) := tot c.xs (fun x => ask p x.i c.xs.length)
def vol (c : Cell) := tot c.xs (fun x => density x.i)
def share (p : Scheme) (c : Cell) := tot c.xs (fun x => unit p x.i)
def cap (p : Scheme) (c : Cell) := tot c.xs (fun x => allowance p x.i c.xs.length)

theorem allowanceSum (p : Scheme) (m : Nat) (xs : List Occ) :
    tot xs (capa p) + rho p*tot xs (room p m) ≤ tot xs (fun x => allowance p x.i m) := by
  induction xs with
  | nil => simp [tot]
  | cons x xs ih =>
    have h := axisBound p (axis p x.i false) m x.rowDup
    have k := axisBound p (axis p x.i true) m x.colDup
    simp only [tot,List.map_cons,List.sum_cons,Nat.mul_add,capa,room,allowance] at *
    omega

theorem part (t : Cut) (m : Fin 27) (xs : List Occ) :
    m.val*(1800*((param t).rate*tot xs (fun x => density x.i) +
      tot xs (fun x => allowance (scheme t) x.i m.val)) +
      (param t).b*tot xs (fun x => unit (scheme t) x.i)) ≤
    1800*(m.val*tot xs (fun x => ask (scheme t) x.i m.val) + xs.length*(param t).rebate) := by
  induction xs with
  | nil => simp [tot]
  | cons x xs ih =>
    have z := cellTable t x.i m
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons,left,Nat.mul_add,
      Nat.add_mul,Nat.one_mul] at *
    omega

theorem oneCell (t : Cut) (c : Cell) :
    1800*((param t).rate*vol c+cap (scheme t) c)+(param t).b*share (scheme t) c ≤
    1800*(load (scheme t) c+(param t).rebate) := by
  by_cases h : 0<c.xs.length
  · have z := part t ⟨c.xs.length,by have := c.size; omega⟩ c.xs
    apply Nat.le_of_mul_le_mul_left _ h
    rw [Nat.mul_left_comm c.xs.length 1800, Nat.mul_add c.xs.length (load (scheme t) c)]
    exact z
  · have e : c.xs=[] := List.length_eq_zero_iff.mp (by omega)
    simp [vol,cap,share,load,tot,e]

theorem cells (t : Cut) (cs : List Cell) :
    1800*((param t).rate*tot cs vol + tot cs (fee (scheme t)) +
      rho (scheme t)*tot cs (free (scheme t))) + (param t).b*tot cs (share (scheme t)) ≤
    1800*(tot cs (load (scheme t)) + cs.length*(param t).rebate) := by
  induction cs with
  | nil => simp [tot]
  | cons c cs ih =>
    have z := oneCell t c
    have h : fee (scheme t) c + rho (scheme t)*free (scheme t) c ≤ cap (scheme t) c :=
      allowanceSum _ _ _
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.add_mul,Nat.one_mul] at *
    omega

structure Rect where
  kind : Kind
  deg : Nat
def price (p : Scheme) (r : Rect) := (entry p r.kind).T
def earned (p : Scheme) (r : Rect) := price p r*r.deg

-- Incidence identities and label capacities for any chosen subfamily.
-- Only one inequality about slot use and one about singleton groups
-- are supplied. The score and the maximum-degree bound are outputs.
structure Data where
  cs : List Cell
  vs : List Pair
  rs : List Rect
  gs : List Group
  meet : ∀ p, tot cs (load p)=tot vs (req p)
  triple : tot vs copies=tot gs units
  roomBound : ∀ p, tot gs singles≤tot cs (free p)
  slots : ∀ p, tot vs (basic p) + tau p*tot gs Group.ends ≤ tot cs (fee p)
  partners : ∀ p, tot vs (gain p)=tot rs (earned p)
  areas : ∀ p, tot cs (share p)=1800*tot rs (price p)

theorem master (g : Data) (t : Cut) :
    (param t).rate*tot g.cs vol + (param t).b*tot g.rs (price (scheme t)) ≤
      g.cs.length*(param t).rebate + tot g.rs (earned (scheme t)) := by
  have H := cells t g.cs
  rw [g.meet,g.areas,Nat.mul_left_comm (param t).b 1800] at H
  have P := pairs (scheme t) g.vs
  rw [g.triple,g.partners] at P
  have := groups g.gs (scheme t)
  have := g.slots (scheme t)
  have := Nat.mul_le_mul_left (rho (scheme t)) (g.roomBound (scheme t))
  omega

theorem degCut (p : Scheme) (k : Nat) (rs : List Rect) (h : ∀ v ∈ rs, v.deg≤k) :
    tot rs (earned p) ≤ k*tot rs (price p) := by
  induction rs with
  | nil => simp [tot]
  | cons v rs ih =>
    have z : earned p v≤k*price p v := by
      rw [earned,Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (h _ (by simp))
    have := ih (fun r hr => h r (by simp [hr]))
    simp only [tot,List.map_cons,List.sum_cons,Nat.mul_add] at *
    omega

theorem uniform (rs : List Rect) :
    tot rs (price 2)=3960*rs.length ∧ tot rs (earned 2)=3960*tot rs Rect.deg := by
  induction rs with
  | nil => simp [tot]
  | cons r rs ih =>
    have h : price 2 r=3960 := (by decide : ∀ i : Kind, (entry 2 i).T=3960) r.kind
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one] at *
    rw [earned,h]
    omega

def Low (t : Cut) (rs : List Rect) : Prop :=
  (∀ v ∈ rs, v.deg≤(param t).b) ∨ (t=6 ∧ tot rs Rect.deg≤36*rs.length)

theorem bound (g : Data) (t : Cut) (h : Low t g.rs) :
    (param t).rate*tot g.cs vol ≤ g.cs.length*(param t).rebate := by
  have z := master g t
  rcases h with hv | ⟨rfl,low⟩
  · have := degCut (scheme t) _ g.rs hv
    omega
  · change 3482*tot g.cs vol+36*tot g.rs (price 2) ≤ g.cs.length*95760 + tot g.rs (earned 2) at z
    change 3482*tot g.cs vol ≤ g.cs.length*95760
    have := uniform g.rs
    omega

theorem oneBase (g : Data) (t : Cut) (h : Low t g.rs) (n : g.cs.length=3136) :
    tot g.cs vol ≤ (param t).U := by
  have u := bound g t h
  rw [n] at u
  have H := (limits t).2.2
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt u H))

theorem surplus (g : Data) (Y : Nat) (edges : tot g.rs Rect.deg=2*Y)
    (n : g.cs.length=290472000) (d : 8133216000≤tot g.cs vol) :
    18*g.rs.length+63669116≤Y := by
  have z := master g 6
  change 3482*tot g.cs vol+36*tot g.rs (price 2) ≤ g.cs.length*95760 + tot g.rs (earned 2) at z
  have := uniform g.rs
  omega
end Sum

namespace Prune
open Sum Geometry

-- Costs of a deletion step count an edge at its first removed endpoint.
-- The data records the two exact changes in the price and edge totals.
inductive Steps (p : Scheme) (k : Nat) : List Rect → List Rect → Prop where
  | stop (rs : List Rect) : Steps p k rs rs
  | pop {before after last : List Rect} (i : Kind) (ns : List Kind)
      (vertices : tot before (price p)=tot after (price p)+(entry p i).T)
      (edges : tot before (earned p)=tot after (earned p)+
          tot ns (fun j => (entry p i).T+(entry p j).T))
      (cheap : tot ns (fun j => (entry p i).T+(entry p j).T)≤k*(entry p i).T)
      (rest : Steps p k after last) : Steps p k before last

theorem transfer {p : Scheme} {k : Nat} {xs ys : List Rect}
    (h : Steps p k xs ys) :
    tot xs (earned p)+k*tot ys (price p)≤tot ys (earned p)+k*tot xs (price p) := by
  induction h with
  | stop => exact Nat.le_refl _
  | pop i ns v e c r ih => rw [v,e,Nat.mul_add]; omega

def floorRate (t : Cut) (i : Kind) :=
  (param t).b*(entry (scheme t) i).T / ((entry (scheme t) i).T+(entry (scheme t) 5).T)

theorem rates : ∀ t : Cut, ∀ i : Kind,
    (entry (scheme t) i).T≤(entry (scheme t) 5).T ∧
    floorRate t i*((entry (scheme t) i).T+(entry (scheme t) 5).T)≤
      (param t).b*(entry (scheme t) i).T ∧
    (if t.val≤1 then 8 else if t.val≤5 then 9 else 18)≤floorRate t i := by decide

theorem priceBound (t : Cut) (i : Kind) (ns : List Kind) :
    tot ns (fun j => (entry (scheme t) i).T+(entry (scheme t) j).T) ≤
      ns.length*((entry (scheme t) i).T+(entry (scheme t) 5).T) := by
  induction ns with
  | nil => simp [tot]
  | cons j js ih =>
    have := (rates t j).1
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega

theorem support (t : Cut) (i : Kind) (ns : List Kind)
    (stable : (param t).b*(entry (scheme t) i).T <
      tot ns (fun j => (entry (scheme t) i).T+(entry (scheme t) j).T)) :
    (if t.val≤1 then 9 else if t.val≤5 then 10 else 19) ≤ ns.length ∧
    floorRate t i < ns.length := by
  have h := rates t i
  have z := priceBound t i ns
  have pos : floorRate t i < ns.length :=
    Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h.2.1 (Nat.lt_of_lt_of_le stable z))
  have hv := h.2.2
  by_cases u : t.val≤1
  · simp only [if_pos u] at hv ⊢; omega
  by_cases v : t.val≤5 <;> simp [u,v] at hv ⊢ <;> omega

theorem localBound (g : Data) (t : Cut) (n : g.cs.length=3136) (rest : List Rect)
    (steps : Steps (scheme t) (param t).b g.rs rest)
    (low : ∀ v ∈ rest, v.deg≤(param t).b) :
    tot g.cs vol≤(param t).U := by
  have z := master g t
  have c := transfer steps
  have a := degCut (scheme t) _ rest low
  have w : (param t).rate*tot g.cs vol ≤ 3136*(param t).rebate := by rw [n] at z; omega
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt w (limits t).2.2))

-- Each based family left after an attack on the original stable set
-- can be peeled down to a low-degree remainder in the applications.
structure Reduced (t : Cut) where
  data : Data
  rest : List Rect
  n : data.cs.length=3136
  steps : Steps (scheme t) (param t).b data.rs rest
  low : ∀ v ∈ rest, v.deg≤(param t).b

def kept {t : Cut} (r : Reduced t) := tot r.data.cs vol
theorem manyBases (t : Cut) (xs : List (Reduced t)) :
    tot xs kept≤xs.length*(param t).U := by
  induction xs with
  | nil => simp [tot]
  | cons r xs ih =>
    have z : kept r≤(param t).U := localBound r.data t r.n r.rest r.steps r.low
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega

def mass (i : Kind) := area i*density i
theorem lost (xs : List Kind) : tot xs mass ≤ 72*xs.length := by
  induction xs with
  | nil => simp [tot]
  | cons i xs ih =>
    have z : mass i≤72 := (unitOK 0 i).2.1
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one] at *
    omega

def deficit (t : Cut) := 8133216000-92625*(param t).U

theorem numeric : ∀ t : Cut,
    92625*(param t).U < 8133216000 ∧
    72*((param t).population-1)<deficit t ∧
    ((param t).b+2)*((param t).stars-1)<(param t).population ∧
    (244608-(param t).U)*((param t).bases-1)<deficit t ∧
    16*(param t).periods < 6*deficit t := by decide

theorem resistance (t : Cut) (xs : List (Reduced t)) (removed : List Kind)
    (size : xs.length=92625) (heavy : 8133216000≤tot xs kept+tot removed mass) :
    (param t).population≤removed.length := by
  have u := manyBases t xs
  rw [size] at u
  have h := (numeric t).2.1
  have := lost removed
  unfold deficit at h
  omega

theorem starPacking (t : Cut) (count vertices : Nat) (enough : (param t).population≤vertices)
    (partition : vertices=((param t).b+2)*count) : (param t).stars≤count := by
  have h := (numeric t).2.2.1
  by_cases a : (param t).stars≤count
  · exact a
  · have := Nat.mul_le_mul_left ((param t).b+2)
      (by omega : count≤(param t).stars-1)
    omega

theorem spread (t : Cut) (s : Nat) (z : 8133216000≤92625*(param t).U+
    (244608-(param t).U)*s) : (param t).bases≤s := by
  have h := (numeric t).2.2.2.1
  unfold deficit at h
  by_cases a : (param t).bases≤s
  · exact a
  · have := Nat.mul_le_mul_left (244608-(param t).U)
      (by omega : s≤(param t).bases-1)
    omega

theorem robust (t : Cut) (D R : Nat) (K : Int)
    (input : 168*290472000 ≤ 6*(D : Int)+K) (minCase : K≤16*(R : Int))
    (small : R≤(param t).periods) : 92625*(param t).U < D := by
  have h := (numeric t).2.2.2.2
  unfold deficit at h
  omega
end Prune
namespace Stable
-- Nonnegative weights are monotone under enlarging the vertex set.
-- All sums use the same ambient list. The graph instance lists each
-- rectangle once and sets the weights of nonedges to zero.
variable {V : Type}
def value (xs : List V) (w : V → Nat) (s : V → Bool) :=
  Geometry.tot (xs.filter s) w

theorem mono (xs : List V) (w : V → Nat) (s t : V → Bool)
    (sub : ∀ v, s v=true → t v=true) : value xs w s≤value xs w t := by
  induction xs with
  | nil => simp [value,Geometry.tot]
  | cons v xs ih =>
    have := sub v
    simp only [value,Geometry.tot,List.filter_cons] at *
    cases a : s v <;> cases b : t v <;> simp_all <;> omega

def Good (xs : List V) (w : V → V → Nat) (threshold : V → Nat) (s : V → Bool) :=
  ∀ v, s v=true → threshold v < value xs (w v) s
def InCore (xs : List V) (w : V → V → Nat) (threshold : V → Nat)
    (ambient : V → Bool) (v : V) : Prop :=
  ∃ s : V → Bool, (∀ y, s y=true → ambient y=true) ∧ Good xs w threshold s ∧ s v=true

theorem survives {xs : List V} {w : V → V → Nat} {threshold : V → Nat}
    {s ambient : V → Bool} (good : Good xs w threshold s)
    (sub : ∀ y, s y=true → ambient y=true)
    (v : V) (small : value xs (w v) ambient ≤ threshold v) : s v=false := by
  cases a : s v with
  | false => rfl
  | true =>
    have := mono xs (w v) s ambient sub
    have := good v a
    omega

theorem nested {xs : List V} {w : V → V → Nat} {threshold : V → Nat}
    {s t : V → Bool} (sub : ∀ v, s v=true → t v=true)
    (v : V) (h : InCore xs w threshold s v) : InCore xs w threshold t v := by
  obtain ⟨u,a,b,c⟩ := h
  exact ⟨u,fun y e => sub y (a y e),b,c⟩

-- After choosing any deleted set, a stable survivor lies in the original
-- core and avoids the deleted set. Thus one may bound degrees in the
-- remaining original core, without equating it to the recomputed core.
theorem afterRemoval {xs : List V} {w : V → V → Nat} {k : V → Nat}
    {initial deleted final : V → Bool}
    (small : ∀ v, final v=true → initial v=true ∧ deleted v=false)
    (good : Good xs w k final)
    (rem : V → Bool)
    (covers : ∀ v, InCore xs w k initial v → deleted v=false → rem v=true)
    (edge : V → V → Nat) (b : Nat)
    (low : ∀ v, rem v=true → value xs (edge v) rem≤b) :
    ∀ v, final v=true → value xs (edge v) final≤b := by
  have inc : ∀ v, final v=true → rem v=true := by
    intro v h
    exact covers v ⟨final,fun z e => (small z e).1,good,h⟩ (small v h).2
  intro v h
  exact Nat.le_trans (mono xs (edge v) final rem inc) (low v (inc v h))
end Stable

end S891

#print axioms S891.pairTable
#print axioms S891.constants
#print axioms S891.unitOK
#print axioms S891.cellTable
#print axioms S891.limits
#print axioms S891.Geometry.shortPaths
#print axioms S891.Geometry.gaps
#print axioms S891.Geometry.induced
#print axioms S891.Geometry.extra
#print axioms S891.Geometry.groupBound
#print axioms S891.Geometry.groups
#print axioms S891.Geometry.axisBound
#print axioms S891.Sum.pairs
#print axioms S891.Sum.allowanceSum
#print axioms S891.Sum.part
#print axioms S891.Sum.oneCell
#print axioms S891.Sum.cells
#print axioms S891.Sum.master
#print axioms S891.Sum.degCut
#print axioms S891.Sum.uniform
#print axioms S891.Sum.bound
#print axioms S891.Sum.oneBase
#print axioms S891.Sum.surplus
#print axioms S891.Prune.transfer
#print axioms S891.Prune.rates
#print axioms S891.Prune.priceBound
#print axioms S891.Prune.support
#print axioms S891.Prune.localBound
#print axioms S891.Prune.manyBases
#print axioms S891.Prune.lost
#print axioms S891.Prune.numeric
#print axioms S891.Prune.resistance
#print axioms S891.Prune.starPacking
#print axioms S891.Prune.spread
#print axioms S891.Prune.robust
#print axioms S891.Stable.mono
#print axioms S891.Stable.survives
#print axioms S891.Stable.nested
#print axioms S891.Stable.afterRemoval
