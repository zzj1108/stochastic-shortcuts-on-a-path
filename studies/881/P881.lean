import Std
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace S881
namespace Geometry

-- Applications instantiate these slots with points of the chart.
structure Host (V : Type) where
  E : V → V → Prop
  rev : ∀ {x y}, E x y → E y x
  tri : ∀ {x y z}, E x y → E y z → ¬ E x z
  meet : ∀ {x y u v}, x≠y → E x u → E y u → E x v → E y v → u=v

variable {V : Type} (G : Host V)

theorem head {p c t q : V} (ne : p≠c)
    (pt : G.E p t) (ct : G.E c t) (pq : G.E p q) (cq : G.E c q) :
    t=q := G.meet ne pt ct pq cq

-- Two forced heads p3,p0 on H0 share b0.
theorem middle {p3 p0 b0 a d : V} (e : a=p3) (f : d=p0)
    (l : G.E p3 b0) (r : G.E p0 b0) : ¬ G.E a d := by
  rw [e,f]
  exact G.tri l (G.rev r)

-- H1 and H5 would make two heads share p1 and p2.
theorem flank {p1 p2 u v c4 c5 : V} (ne : p1≠p2)
    (a : G.E p2 u) (b : G.E c4 u) (c : G.E p1 v) (d : G.E c5 v)
    (e : G.E c4 c5) : ¬ (G.E p1 u ∧ G.E p2 v) := by
  rintro ⟨i,j⟩
  have h := G.meet ne i a c j
  subst v
  exact G.tri b (G.rev d) e

-- H2 and H5 would make the heads coincide at the neighbours of p2,c5.
theorem runThree {p1 p2 p3 u v c5 : V} (ne : p2≠c5)
    (a : G.E p3 u) (b : G.E c5 u) (c : G.E p1 v) (d : G.E c5 v)
    (e : G.E p1 p3) : ¬ (G.E p2 u ∧ G.E p2 v) := by
  rintro ⟨i,j⟩
  have h := G.meet ne i b j d
  subst v
  exact G.tri c (G.rev a) e

theorem branch {x u y z : V} (ne : x≠u) (xy : G.E x y) (xz : G.E x z)
    (uz : G.E u z) (uy : G.E u y) : y=z := G.meet ne xy uy xz uz

-- Four successive branch marks identify five Y values. U0 and U4
-- already share v4, while v0 and v8 are joined on the child 9-cycle.
theorem noFour {u0 u4 v0 v4 v8 y0 y1 y2 y3 y4 : V}
    (a : G.E v0 u0) (b : G.E v4 u0) (c : G.E y0 u0)
    (d : G.E v8 u4) (e : G.E v4 u4) (f : G.E y4 u4)
    (ne : v4≠y0) (last : G.E v0 v8) :
    ¬ (y0=y1 ∧ y1=y2 ∧ y2=y3 ∧ y3=y4) := by
  rintro ⟨rfl,rfl,rfl,rfl⟩
  have h := G.meet ne b c e f
  subst u4
  exact G.tri a (G.rev d) last

end Geometry

structure Pay where
  a : Int
  b : Int
  c : Int
deriving DecidableEq

def zero : Pay := ⟨0,0,0⟩
def add (u v : Pay) : Pay := ⟨u.a+v.a,u.b+v.b,u.c+v.c⟩
def le (u v : Pay) : Prop := u.a≤v.a ∧ u.b≤v.b ∧ u.c≤v.c
instance (u v : Pay) : Decidable (le u v) := by unfold le; infer_instance
def sum (vs : List Pay) : Pay := vs.foldr add zero

def score (u v w x y : Nat) : Pay :=
  match 16*u+8*v+4*w+2*x+y with
  | 0 => ⟨-12,-8,-8⟩
  | 1 => ⟨-16,-12,-8⟩
  | 2 => ⟨0,0,1⟩
  | 3 => ⟨-3,0,1⟩
  | 4 => ⟨0,0,-8⟩
  | 5 => ⟨0,-4,-8⟩
  | 6 => ⟨1,-2,1⟩
  | 7 => ⟨5,0,1⟩
  | 8 => ⟨0,0,1⟩
  | 9 => ⟨-4,0,1⟩
  | 12 => ⟨1,-2,1⟩
  | 13 => ⟨0,1,1⟩
  | 16 => ⟨-16,-12,-8⟩
  | 17 => ⟨-13,-10,-8⟩
  | 18 => ⟨-4,0,1⟩
  | 19 => ⟨0,4,1⟩
  | 20 => ⟨0,-4,-8⟩
  | 22 => ⟨0,1,1⟩
  | 24 => ⟨-3,0,1⟩
  | 25 => ⟨0,4,1⟩
  | 28 => ⟨5,0,1⟩
  | _ => zero
namespace State
abbrev Mask := Fin 64
def bits (m : Mask) (i : Nat) : Nat := (m.val / (2^(i%6)))%2
def six := [0,1,2,3,4,5]
def count (m : Mask) := (six.map (bits m)).sum
def legal (m : Mask) : Bool :=
  let h := bits m
  decide (h 0+h 2+h 4≤2 ∧ h 1+h 3+h 5≤2)

-- Long flags in mask l are indexed by the middle edge (i,i+1).
def compatible (m l : Mask) : Bool :=
  let h := bits m
  let g := bits l
  six.all (fun i => if h i * h (i+1) == 0 then true else
    decide (g i=1 ∧ 1≤g (i+5)+g (i+1) ∧
      (h (i+2)=1 → 1≤g (i+5)+g (i+2))))
def floorL (m : Mask) : Nat :=
  let h := bits m
  let n := count m
  let a := (six.map fun i => h i*h (i+1)).sum
  if n=4 then (if a=2 then 4 else 3)
  else if n=3 then (if a=2 then 3 else 2)
  else if a=1 then 2 else 0

def bill (m : Mask) : Pay :=
  let h := bits m
  sum (six.map fun i => if h i == 1 then
    score (h (i+1)) (h (i+2)) (h (i+3)) (h (i+4)) (h (i+5)) else zero)
def demand (m l : Nat) : Pay :=
  ⟨29*(m:Int)-58-16*(l:Int),18*(m:Int)-52-4*(l:Int),10*(m:Int)-36⟩

theorem localScore : ∀ m : Mask, legal m=true →
    le (demand (count m) (floorL m)) (bill m) := by decide +kernel

theorem shortTable : ∀ m l : Mask, legal m=true → compatible m l=true →
    floorL m≤count l := by decide +kernel

theorem stateBound (m l : Mask) (a : legal m=true) (b : compatible m l=true) :
    le (demand (count m) (count l)) (bill m) := by
  have h := localScore m a
  have k := shortTable m l a b
  simp only [le,demand] at *
  omega
end State

namespace Track
abbrev Start := Fin 4
abbrev Node := Fin 16
abbrev Choice := Fin 4
def entry (s : Start) : Node := ⟨s.val*4, by omega⟩
-- node = 8*s(i+1)+4*s(i+2)+run(t,i)
-- choice = 2*s(i+3)+t(i+1)
def permit (i : Node) (a : Choice) : Bool :=
  let u := i.val/8
  let v := (i.val/4)%2
  let r := i.val%4
  let x := a.val/2
  let y := a.val%2
  decide (u*x=0 ∧ v*r*y=0 ∧ r+y≤3)
def turn (i : Node) (a : Choice) : Node :=
  ⟨(8*((i.val/4)%2)+4*(a.val/2)+(i.val%4+1)*(a.val%2))%16, by omega⟩
def cost (i : Node) (a : Choice) : Pay :=
  score (if i.val%4=0 then 0 else 1) (a.val/2)
    ((i.val/4)%2) (i.val/8) (a.val%2)

-- Upper potentials for each time, start and node.
def bound (k : Nat) (s : Start) (i : Node) : Pay :=
  let row : List Pay := match k*4+s.val with
  | 0 => [⟨0,0,0⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 4 => [⟨-12,-8,-8⟩,⟨-16,-12,-8⟩,⟨-300,-296,-299⟩,⟨-300,-296,-299⟩,⟨0,0,1⟩,⟨-4,0,1⟩,⟨-300,-296,-299⟩,⟨-300,-296,-299⟩,⟨-299,-299,-299⟩,⟨-295,-300,-299⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-295,-300,-299⟩,⟨-300,-299,-299⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 8 => [⟨-24,-16,-16⟩,⟨-28,-20,-16⟩,⟨-29,-22,-16⟩,⟨-300,-296,-299⟩,⟨-12,-8,-7⟩,⟨-16,-8,-7⟩,⟨-16,-8,-7⟩,⟨-300,-292,-298⟩,⟨0,0,-7⟩,⟨0,-4,-7⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨1,0,2⟩,⟨0,1,2⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 12 => [⟨0,0,-6⟩,⟨-3,0,-6⟩,⟨0,0,-6⟩,⟨-42,-32,-24⟩,⟨-24,-16,-15⟩,⟨-28,-16,-15⟩,⟨-28,-16,-15⟩,⟨-29,-18,-15⟩,⟨2,2,3⟩,⟨6,0,3⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-11,-8,-6⟩,⟨-12,-7,-6⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 16 => [⟨2,2,4⟩,⟨-1,2,4⟩,⟨6,4,4⟩,⟨-13,-10,-14⟩,⟨0,0,-5⟩,⟨-4,0,-5⟩,⟨-3,4,-5⟩,⟨0,4,-5⟩,⟨-10,-6,-5⟩,⟨-6,-8,-5⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-23,-16,-14⟩,⟨-24,-15,-14⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 20 => [⟨-10,-6,-4⟩,⟨-13,-6,-4⟩,⟨-6,-4,-4⟩,⟨-7,-6,-4⟩,⟨3,4,5⟩,⟨-2,2,5⟩,⟨-1,6,5⟩,⟨6,8,5⟩,⟨0,0,-13⟩,⟨0,-4,-13⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨5,4,-4⟩,⟨0,1,-4⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 24 => [⟨0,0,-12⟩,⟨-3,0,-12⟩,⟨0,0,-12⟩,⟨-19,-14,-12⟩,⟨-9,-4,-3⟩,⟨-14,-6,-3⟩,⟨-13,-2,-3⟩,⟨-6,0,-3⟩,⟨6,4,-3⟩,⟨10,4,-3⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨11,8,6⟩,⟨3,5,6⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 28 => [⟨6,4,-2⟩,⟨3,4,-2⟩,⟨10,8,-2⟩,⟨-13,-10,-20⟩,⟨0,0,-11⟩,⟨-4,0,-11⟩,⟨-3,4,-11⟩,⟨0,4,-11⟩,⟨12,6,7⟩,⟨16,8,7⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-1,0,-2⟩,⟨-9,-3,-2⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 32 => [⟨12,8,8⟩,⟨9,6,8⟩,⟨16,12,8⟩,⟨-3,-2,-10⟩,⟨7,8,-1⟩,⟨2,4,-1⟩,⟨3,8,-1⟩,⟨10,12,-1⟩,⟨0,0,-1⟩,⟨4,0,-1⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨5,4,-10⟩,⟨0,1,-10⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 36 => [⟨0,0,0⟩,⟨-3,0,0⟩,⟨4,4,0⟩,⟨3,2,0⟩,⟨13,12,9⟩,⟨8,8,9⟩,⟨9,10,9⟩,⟨16,16,9⟩,⟨10,8,-9⟩,⟨10,4,-9⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨15,12,0⟩,⟨7,9,0⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 1 => [⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨0,0,0⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 5 => [⟨-300,-300,-299⟩,⟨-300,-300,-299⟩,⟨-300,-296,-299⟩,⟨-300,-296,-299⟩,⟨-300,-300,-299⟩,⟨-300,-300,-299⟩,⟨-300,-296,-299⟩,⟨-300,-296,-299⟩,⟨0,0,-8⟩,⟨0,-4,-8⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨1,-2,1⟩,⟨0,1,1⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 9 => [⟨0,0,-7⟩,⟨-3,0,-7⟩,⟨0,0,-7⟩,⟨-300,-296,-299⟩,⟨-300,-296,-298⟩,⟨-300,-300,-298⟩,⟨-300,-296,-298⟩,⟨-300,-292,-298⟩,⟨2,2,2⟩,⟨6,-2,2⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-295,-296,-298⟩,⟨-300,-299,-298⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 13 => [⟨2,2,3⟩,⟨-1,2,3⟩,⟨6,2,3⟩,⟨-13,-10,-15⟩,⟨0,0,-6⟩,⟨-4,0,-6⟩,⟨-3,4,-6⟩,⟨0,4,-6⟩,⟨-294,-296,-297⟩,⟨-290,-296,-297⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-295,-292,-297⟩,⟨-300,-295,-297⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 17 => [⟨-10,-6,-5⟩,⟨-14,-10,-5⟩,⟨-14,-8,-5⟩,⟨-7,-8,-5⟩,⟨3,2,4⟩,⟨-2,2,4⟩,⟨-1,6,4⟩,⟨6,6,4⟩,⟨0,0,-14⟩,⟨0,-4,-14⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨5,4,-5⟩,⟨0,1,-5⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 21 => [⟨0,0,-13⟩,⟨-3,0,-13⟩,⟨0,0,-13⟩,⟨-27,-18,-13⟩,⟨-10,-6,-4⟩,⟨-14,-6,-4⟩,⟨-14,-6,-4⟩,⟨-14,-4,-4⟩,⟨6,2,-4⟩,⟨10,4,-4⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨11,6,5⟩,⟨3,3,5⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 25 => [⟨6,4,-3⟩,⟨3,2,-3⟩,⟨10,8,-3⟩,⟨-13,-10,-21⟩,⟨0,0,-12⟩,⟨-4,0,-12⟩,⟨-3,4,-12⟩,⟨0,4,-12⟩,⟨12,4,6⟩,⟨16,6,6⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-9,-4,-3⟩,⟨-10,-5,-3⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 29 => [⟨12,6,7⟩,⟨9,4,7⟩,⟨16,10,7⟩,⟨-3,-2,-11⟩,⟨7,8,-2⟩,⟨2,4,-2⟩,⟨3,6,-2⟩,⟨10,12,-2⟩,⟨0,0,-2⟩,⟨0,-4,-2⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨5,4,-11⟩,⟨0,1,-11⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 33 => [⟨0,0,-1⟩,⟨-3,0,-1⟩,⟨0,0,-1⟩,⟨3,0,-1⟩,⟨13,10,8⟩,⟨8,6,8⟩,⟨9,8,8⟩,⟨16,14,8⟩,⟨10,8,-10⟩,⟨10,4,-10⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨15,12,-1⟩,⟨7,9,-1⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 37 => [⟨10,8,-9⟩,⟨7,8,-9⟩,⟨10,8,-9⟩,⟨-13,-10,-9⟩,⟨0,0,0⟩,⟨-4,0,0⟩,⟨-3,4,0⟩,⟨0,4,0⟩,⟨16,10,0⟩,⟨20,12,0⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨21,14,9⟩,⟨13,11,9⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 2 => [⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨0,0,0⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 6 => [⟨0,0,1⟩,⟨-3,0,1⟩,⟨-300,-296,-299⟩,⟨-300,-296,-299⟩,⟨-300,-300,-299⟩,⟨-300,-300,-299⟩,⟨-300,-296,-299⟩,⟨-300,-296,-299⟩,⟨-299,-299,-299⟩,⟨-295,-300,-299⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-295,-300,-299⟩,⟨-300,-299,-299⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 10 => [⟨-12,-8,-7⟩,⟨-16,-12,-7⟩,⟨-16,-10,-7⟩,⟨-300,-296,-299⟩,⟨0,0,2⟩,⟨-4,0,2⟩,⟨-3,4,2⟩,⟨-300,-292,-298⟩,⟨-294,-298,-298⟩,⟨-290,-300,-298⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-295,-296,-298⟩,⟨-300,-299,-298⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 14 => [⟨-24,-16,-15⟩,⟨-28,-20,-15⟩,⟨-29,-22,-15⟩,⟨-29,-20,-15⟩,⟨-12,-8,-6⟩,⟨-16,-8,-6⟩,⟨-16,-8,-6⟩,⟨-16,-6,-6⟩,⟨0,0,-6⟩,⟨0,-4,-6⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨2,4,3⟩,⟨0,1,3⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 18 => [⟨0,0,-5⟩,⟨-3,0,-5⟩,⟨0,0,-5⟩,⟨-42,-32,-23⟩,⟨-24,-16,-14⟩,⟨-28,-16,-14⟩,⟨-28,-16,-14⟩,⟨-29,-18,-14⟩,⟨3,2,4⟩,⟨7,4,4⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-11,-6,-5⟩,⟨-12,-7,-5⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 22 => [⟨3,4,5⟩,⟨0,2,5⟩,⟨7,8,5⟩,⟨-13,-10,-13⟩,⟨0,0,-4⟩,⟨-4,0,-4⟩,⟨-3,4,-4⟩,⟨0,4,-4⟩,⟨-10,-6,-4⟩,⟨-6,-6,-4⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-23,-16,-13⟩,⟨-24,-15,-13⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 26 => [⟨-9,-4,-3⟩,⟨-13,-6,-3⟩,⟨-6,-2,-3⟩,⟨-6,-2,-3⟩,⟨4,8,6⟩,⟨-1,4,6⟩,⟨0,6,6⟩,⟨7,12,6⟩,⟨0,0,-12⟩,⟨0,-4,-12⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨5,4,-3⟩,⟨0,1,-3⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 30 => [⟨0,0,-11⟩,⟨-3,0,-11⟩,⟨0,0,-11⟩,⟨-19,-12,-11⟩,⟨-9,-2,-2⟩,⟨-13,-4,-2⟩,⟨-13,-2,-2⟩,⟨-6,2,-2⟩,⟨7,8,-2⟩,⟨10,4,-2⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨12,12,7⟩,⟨4,9,7⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 34 => [⟨7,8,-1⟩,⟨4,8,-1⟩,⟨10,8,-1⟩,⟨-13,-10,-19⟩,⟨0,0,-10⟩,⟨-4,0,-10⟩,⟨-3,4,-10⟩,⟨0,4,-10⟩,⟨13,10,8⟩,⟨17,12,8⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-1,2,-1⟩,⟨-9,-1,-1⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 38 => [⟨13,12,9⟩,⟨10,10,9⟩,⟨17,16,9⟩,⟨-3,-2,-9⟩,⟨7,8,0⟩,⟨3,8,0⟩,⟨4,12,0⟩,⟨10,12,0⟩,⟨0,0,0⟩,⟨4,2,0⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨5,4,-9⟩,⟨0,1,-9⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 3 => [⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨0,0,0⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 7 => [⟨-300,-300,-299⟩,⟨-300,-300,-299⟩,⟨-300,-296,-299⟩,⟨-300,-296,-299⟩,⟨-300,-300,-299⟩,⟨-300,-300,-299⟩,⟨-300,-296,-299⟩,⟨-300,-296,-299⟩,⟨1,-2,1⟩,⟨5,0,1⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-295,-300,-299⟩,⟨-300,-299,-299⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 11 => [⟨1,0,2⟩,⟨-2,-2,2⟩,⟨5,4,2⟩,⟨-300,-296,-299⟩,⟨-300,-296,-298⟩,⟨-300,-300,-298⟩,⟨-300,-296,-298⟩,⟨-300,-292,-298⟩,⟨-294,-298,-298⟩,⟨-290,-300,-298⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-295,-296,-298⟩,⟨-300,-299,-298⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 15 => [⟨-11,-8,-6⟩,⟨-15,-12,-6⟩,⟨-15,-12,-6⟩,⟨-8,-6,-6⟩,⟨2,4,3⟩,⟨-3,0,3⟩,⟨-2,2,3⟩,⟨5,8,3⟩,⟨-294,-296,-297⟩,⟨-290,-296,-297⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-295,-292,-297⟩,⟨-300,-295,-297⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 19 => [⟨-23,-16,-14⟩,⟨-27,-20,-14⟩,⟨-28,-22,-14⟩,⟨-28,-22,-14⟩,⟨-11,-6,-5⟩,⟨-15,-8,-5⟩,⟨-15,-8,-5⟩,⟨-15,-8,-5⟩,⟨5,4,-5⟩,⟨2,0,-5⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨10,8,4⟩,⟨2,5,4⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 23 => [⟨5,4,-4⟩,⟨2,4,-4⟩,⟨2,4,-4⟩,⟨-41,-32,-22⟩,⟨-23,-16,-13⟩,⟨-27,-16,-13⟩,⟨-27,-16,-13⟩,⟨-28,-18,-13⟩,⟨11,6,5⟩,⟨15,8,5⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-10,-8,-4⟩,⟨-11,-5,-4⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 27 => [⟨11,8,6⟩,⟨8,6,6⟩,⟨15,12,6⟩,⟨-11,-6,-12⟩,⟨5,4,-3⟩,⟨1,4,-3⟩,⟨2,8,-3⟩,⟨2,8,-3⟩,⟨-9,-4,-3⟩,⟨-5,-8,-3⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨-22,-16,-12⟩,⟨-23,-15,-12⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 31 => [⟨-1,0,-2⟩,⟨-5,-4,-2⟩,⟨-5,-4,-2⟩,⟨2,2,-2⟩,⟨12,12,7⟩,⟨7,8,7⟩,⟨8,10,7⟩,⟨15,16,7⟩,⟨5,4,-11⟩,⟨5,0,-11⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨7,8,-2⟩,⟨5,5,-2⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 35 => [⟨5,4,-10⟩,⟨2,4,-10⟩,⟨5,4,-10⟩,⟨-18,-14,-10⟩,⟨-1,2,-1⟩,⟨-5,0,-1⟩,⟨-5,0,-1⟩,⟨-5,0,-1⟩,⟨15,12,-1⟩,⟨12,8,-1⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨20,16,8⟩,⟨12,13,8⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | 39 => [⟨15,12,0⟩,⟨12,12,0⟩,⟨12,12,0⟩,⟨-8,-6,-18⟩,⟨5,4,-9⟩,⟨1,4,-9⟩,⟨2,8,-9⟩,⟨5,8,-9⟩,⟨21,14,9⟩,⟨25,16,9⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩,⟨0,0,0⟩,⟨-1,3,0⟩,⟨-300,-300,-300⟩,⟨-300,-300,-300⟩]
  | _ => []
  row.getD i.val zero

theorem ends : ∀ s : Start,
    bound 0 s (entry s)=zero ∧ le (bound 9 s (entry s)) zero := by decide

theorem step : ∀ (k : Fin 9) (s : Start) (i : Node) (a : Choice),
    permit i a=true →
    le (add (bound k.val s i) (cost i a)) (bound (k.val+1) s (turn i a)) := by
  decide +kernel

inductive Walk (s : Start) : Nat → Node → List Pay → Prop where
  | initial : Walk s 0 (entry s) []
  | extend {k i vs} (path : Walk s k i vs) (a : Choice) (ok : permit i a=true)
      (lt : k<9) : Walk s (k+1) (turn i a) (cost i a::vs)

theorem telescope {s k i vs} (walk : Walk s k i vs) :
    le (sum vs) (bound k s i) := by
  induction walk with
  | initial =>
    rw [(ends _).1]
    simp [sum,le]
  | @extend k i vs path a ok lt ih =>
    have h := step ⟨k,lt⟩ s i a ok
    change le (add (cost i a) (sum vs)) _
    simp only [le,add] at h ih ⊢
    omega

structure Ring where
  s : Start
  values : List Pay
  walk : Walk s 9 (entry s) values

theorem period (r : Ring) : le (sum r.values) zero := by
  have h := telescope r.walk
  have t := (ends r.s).2
  unfold le at *
  omega
end Track


namespace Ledger
structure Row where
  m : State.Mask
  l : State.Mask
  good : State.legal m=true
  ok : State.compatible m l=true

def M (rs : List Row) := (rs.map fun r => State.count r.m).sum
def L (rs : List Row) := (rs.map fun r => State.count r.l).sum
def dues (rs : List Row) := sum (rs.map fun r => State.bill r.m)
def paid (ts : List Track.Ring) := sum (ts.map fun t => sum t.values)

theorem under (rs : List Row) :
    29*(M rs:Int)-58*rs.length-16*(L rs:Int)≤(dues rs).a ∧
    18*(M rs:Int)-52*rs.length-4*(L rs:Int)≤(dues rs).b ∧
    10*(M rs:Int)-36*rs.length≤(dues rs).c := by
  induction rs with
  | nil => decide
  | cons r rs ih =>
    have h := State.stateBound _ _ r.good r.ok
    simp only [le,State.demand,M,L,dues,sum,List.map_cons,List.foldr_cons,
               List.sum_cons,List.length_cons,add] at *
    omega

theorem over (ts : List Track.Ring) : le (paid ts) zero := by
  induction ts with
  | nil => decide
  | cons t ts ih =>
    have h := Track.period t
    simp only [paid,sum,List.map_cons,List.foldr_cons,le,add,zero] at *
    omega

-- The graph supplies one row per state and one ring per short claw orbit.
-- Conservation is the reindexing of the same marked occurrences.
structure Data where
  rs : List Row
  ts : List Track.Ring
  same : dues rs = paid ts
  nine : M rs = 9*ts.length

theorem trade (d : Data) :
    29*M d.rs ≤ 58*d.rs.length+16*L d.rs ∧
    9*M d.rs ≤ 26*d.rs.length+2*L d.rs ∧
    5*M d.rs ≤ 18*d.rs.length := by
  have i := under d.rs
  rw [d.same] at i
  have j := over d.ts
  simp only [le,zero] at j
  omega

theorem longer (d : Data) (u : Nat)
    (part : M d.rs + u = 6*d.rs.length) :
    12*d.rs.length ≤ 5*u ∧
    116*d.rs.length ≤ 29*u+16*L d.rs ∧
    28*d.rs.length ≤ 9*u+2*L d.rs := by
  have := trade d
  omega

theorem cycles (d : Data) (b : Nat)
    (part : 10*b+L d.rs=6*d.rs.length) :
    5*d.ts.length≤2*d.rs.length ∧
    261*d.ts.length+160*b≤154*d.rs.length ∧
    81*d.ts.length+20*b≤38*d.rs.length := by
  have := trade d
  have h := d.nine
  omega

-- Input: each pentagon without a fixed point has at least three labels
-- off transpositions; a copy has twelve pentagons.
theorem oddCover (P free l : Nat)
    (cover : 58094400≤free+12*P) (odd : 15*free≤l) :
    871416000≤l+180*P := by omega

theorem globalCap (d : Data) (P free b : Nat)
    (mass : d.rs.length+10*P=2662660000)
    (part : 10*b+L d.rs=6*d.rs.length)
    (cover : 58094400≤free+12*P) (odd : 15*free≤L d.rs) :
    261*(d.ts.length+b)+328*P≤562605534400 ∧
    d.ts.length+b≤2155576760 := by
  have h := oddCover _ _ _ cover odd
  have k := cycles d b part
  omega

theorem lower (d : Data) (P u : Nat)
    (mass : d.rs.length+10*P=2662660000)
    (part : M d.rs+u=6*d.rs.length) :
    12*2662660000≤120*P+5*u ∧
    116*2662660000≤1160*P+29*u+16*L d.rs ∧
    28*2662660000≤280*P+9*u+2*L d.rs := by
  have := longer d u part
  omega

theorem positive (d : Data) (P u : Nat)
    (mass : d.rs.length+10*P=2662660000)
    (part : M d.rs+u=6*d.rs.length)
    (small : u<6390384000 ∨ 29*u+16*L d.rs<116*2662660000 ∨
       9*u+2*L d.rs<28*2662660000) : 0<P := by
  have := lower d P u mass part
  omega

theorem mono (d : Data) (u : Nat)
    (mass : d.rs.length=2662660000)
    (part : M d.rs+u=6*d.rs.length) :
    6390384000≤u ∧ d.ts.length≤1065064000 ∧
    (L d.rs=871416000 → d.ts.length≤645122360 ∧ 10169858760≤u) := by
  have k := d.nine
  have := trade d
  omega


structure Pentagon where
  fixed : Nat
  pairs : Nat
  rest : Nat
  labels : fixed+2*pairs+rest=55
  gap : rest=0 ∨ 3≤rest

def F (ps : List Pentagon) := (ps.map Pentagon.fixed).sum
def W (ps : List Pentagon) := (ps.map Pentagon.rest).sum

theorem oddSum (ps : List Pentagon) :
    3*ps.length ≤ W ps + 3*F ps := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have := p.labels
    have g := p.gap
    simp only [W,F,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem extreme (ps : List Pentagon) (nf : F ps=0) (lim : W ps=3*ps.length) :
    ∀ p ∈ ps, p.fixed=0 ∧ p.pairs=26 ∧ p.rest=3 := by
  induction ps with
  | nil => simp
  | cons q ps ih =>
    have k := oddSum ps
    have h := q.labels
    have g := q.gap
    simp only [W,F,List.map_cons,List.sum_cons,List.length_cons] at *
    intro p hp
    rcases List.mem_cons.mp hp with e|e
    · subst p; omega
    · exact ih (by omega) (by omega) p e

-- Extra nonnegative terms paid by states at the rounded ceiling.
def excess (m : State.Mask) : Nat :=
  let n := State.count m
  if n=0 then 58 else if n=1 then 17 else
    if n=4 ∧ State.floorL m=4 then 6 else 0
theorem fee : ∀ m : State.Mask, State.legal m=true →
    29*(State.count m:Int)-58-16*(State.floorL m:Int)+(excess m:Int)≤
      (State.bill m).a := by decide +kernel

def tax (r : Row) : Nat :=
  excess r.m + 16*(State.count r.l - State.floorL r.m)
def taxSum (rs : List Row) := (rs.map tax).sum

theorem feeSum (rs : List Row) :
    29*(M rs:Int)-58*rs.length-16*(L rs:Int)+(taxSum rs:Int)≤(dues rs).a := by
  induction rs with
  | nil => decide
  | cons r rs ih =>
    have h := fee r.m r.good
    have f := State.shortTable r.m r.l r.good r.ok
    simp only [M,L,dues,taxSum,tax,sum,List.map_cons,List.foldr_cons,
               List.sum_cons,List.length_cons,add] at *
    omega

structure World where
  d : Data
  ps : List Pentagon
  P : Nat
  mass : d.rs.length+10*P=2662660000
  size : ps.length=58094400
  fixed : F ps=12*P
  long : L d.rs=5*W ps
  part : 10*(ps.map Pentagon.pairs).sum+L d.rs=6*d.rs.length

def number (w : World) := w.d.ts.length + (w.ps.map Pentagon.pairs).sum

theorem refined (w : World) :
    261*number w + 328*w.P + taxSum w.d.rs ≤ 562605534400 ∧
    number w≤2155576760 := by
  have k := feeSum w.d.rs
  rw [w.d.same] at k
  have j := over w.d.ts
  simp only [le,zero] at j
  have n := w.d.nine
  have f := oddSum w.ps
  have a := w.mass
  have b := w.size
  have c := w.fixed
  have d := w.long
  have e := w.part
  unfold number
  omega

theorem atCeiling (w : World) (h : number w=2155576760) :
    w.P=0 ∧ taxSum w.d.rs≤40 ∧ L w.d.rs=871416000 ∧
    w.d.ts.length=645122360 ∧
    ∀ p ∈ w.ps, p.fixed=0 ∧ p.pairs=26 ∧ p.rest=3 := by
  have g := refined w
  have t := trade w.d
  have q := oddSum w.ps
  have n := w.d.nine
  have a := w.mass
  have b := w.size
  have c := w.fixed
  have d := w.long
  have e := w.part
  unfold number at *
  exact ⟨by omega, by omega, by omega, by omega,
    extreme w.ps (by omega) (by omega)⟩

end Ledger

end S881

#print axioms S881.Geometry.head
#print axioms S881.Geometry.middle
#print axioms S881.Geometry.flank
#print axioms S881.Geometry.runThree
#print axioms S881.Geometry.branch
#print axioms S881.Geometry.noFour
#print axioms S881.State.localScore
#print axioms S881.State.shortTable
#print axioms S881.State.stateBound
#print axioms S881.Track.ends
#print axioms S881.Track.step
#print axioms S881.Track.telescope
#print axioms S881.Track.period
#print axioms S881.Ledger.under
#print axioms S881.Ledger.over
#print axioms S881.Ledger.trade
#print axioms S881.Ledger.longer
#print axioms S881.Ledger.cycles
#print axioms S881.Ledger.oddCover
#print axioms S881.Ledger.globalCap
#print axioms S881.Ledger.lower
#print axioms S881.Ledger.positive
#print axioms S881.Ledger.mono
#print axioms S881.Ledger.oddSum
#print axioms S881.Ledger.extreme
#print axioms S881.Ledger.fee
#print axioms S881.Ledger.feeSum
#print axioms S881.Ledger.refined
#print axioms S881.Ledger.atCeiling
