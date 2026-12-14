import RouteMin
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace PathLaw
open Shortcuts
variable {n : Nat}

def away (h p x : Nat) := x+h<p ∨ p+h<x
def close (h p a : Nat) := a≤p+h ∧ p≤a+h
def micro (a c k : Nat) := (a-c)+(c-a)-k-2
def extraTip (a b x y : Nat) := tent (b-a) (x-a) (b-y)
def blockTip (l A x y : Nat) := if x<l ∧ l≤y then A else 0
def increment (s t u v : Nat) := 2*max (max s t) (max u v)-s-t
def region (l m A B C E x y : Nat) :=
  if x<l then
    if y<l then 0 else if y<l+m then 2*C else if y<l+2*m then B else A
  else if x<l+m then
    if y<l+2*m then (if x+m≤y then A else 0) else B
  else if x<l+2*m ∧ l+2*m≤y then 2*E else 0

theorem oneSaving (a b x y : Fin n) (h : a.val≤b.val) (hxy : x.val<y.val) :
    pathDist x y - d1 a b x y = extraTip a.val b.val x.val y.val := by
  unfold extraTip tent d1 relax pathDist;omega

theorem microSaving (a c x y : Fin n) {h p : Nat} (k : Nat)
    (ha : close h p a.val) (hc : close h p c.val)
    (hx : away h p x.val) (hy : away h p y.val) (hxy : x.val<y.val) :
    pathDist x y - bypass a c k x y =
      blockTip p (micro a.val c.val k) x.val y.val := by
  unfold close at ha hc
  unfold away at hx hy
  unfold blockTip micro bypass pathDist
  split <;> omega

def delta (s t : Nat) := s-t+(t-s)
theorem inc_active (s t u v : Nat) (hu : u≤s) (hv : v≤s) :
    increment s t u v = delta s t := by
  unfold increment delta;omega

def joined (a b c d x y : Fin n) :=
  if x<y then d1 a b x y + d1 c d x y - 2*bothDist (a,b) (c,d) x y else 0

theorem joined_bound (a b c d x y : Fin n) :
    joined a b c d x y≤3*(pathDist a c+pathDist b d) := by
  have h := (compareTwo (a,b) (c,d) (a,b) x y).1
  have k := (compareTwo (a,b) (c,d) (c,d) x y).1
  change d1 a b x y ≤ bothDist (a,b) (c,d) x y + _ at h
  change d1 c d x y ≤ bothDist (a,b) (c,d) x y + _ at k
  dsimp only [moveCost] at h k
  simp only [show pathDist a a=0 from (pathExact n).self _,
    show pathDist b b=0 from (pathExact n).self _,show pathDist c c=0 from (pathExact n).self _,
    show pathDist d d=0 from (pathExact n).self _,show pathDist c a=pathDist a c by unfold pathDist;omega,
    show pathDist d b=pathDist b d by unfold pathDist;omega] at h k
  unfold joined;split <;> omega

private theorem min4 (i j k l d : Nat) (hi : i≤d) (hj : j≤d) :
    i+j-2*min (min i j) (min k l) = increment (d-i) (d-j) (d-k) (d-l) := by
  have eq (a b : Nat) : max (d-a) (d-b)=d-min a b := by omega
  unfold increment
  rw [eq,eq,eq]
  have q : min (min i j) (min k l) ≤ d := Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (Nat.min_le_left _ _) hi)
  generalize min (min i j) (min k l) = v at *
  omega

theorem core_point (a b c d x y : Fin n) {h l m : Nat}
    (ha : close h l a.val) (hc : close h l c.val)
    (hb : close h (l+2*m) b.val) (hd : close h (l+2*m) d.val) (hm : 10*h+10≤m)
    (hx : away h l x.val) (hy : away h l y.val) (hx' : away h (l+2*m) x.val)
    (hy' : away h (l+2*m) y.val) (xy : x.val<y.val) :
    joined a b c d x y =
      increment (extraTip a.val b.val x.val y.val) (extraTip c.val d.val x.val y.val)
        (blockTip l (micro a.val c.val (pathDist b d)) x.val y.val)
        (blockTip (l+2*m) (micro b.val d.val (pathDist a c)) x.val y.val) := by
  have geom : a.val≤b.val ∧ c.val≤d.val ∧ pathDist a c≤pathDist b c ∧ pathDist b d≤pathDist a d := by
    unfold close at *
    unfold pathDist;omega
  rw [joined,if_pos (show x<y from xy),four_routes a b c d x y geom.2.2.1 geom.2.2.2,
    ←oneSaving a b x y geom.1 xy,←oneSaving c d x y geom.2.1 xy,
    ←microSaving a c x y _ ha hc hx hy xy,←microSaving b d x y _ hb hd hx' hy' xy]
  have e : d1 a b x y ≤ pathDist x y := Nat.min_le_left _ _
  have f : d1 c d x y ≤ pathDist x y := Nat.min_le_left _ _
  exact min4 _ _ _ _ _ e f
end PathLaw
