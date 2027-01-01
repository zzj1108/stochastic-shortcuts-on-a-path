import Std
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace S882
namespace Geometry

-- Applications instantiate these slots with points of the chart.
structure Host (V : Type) where
  E : V → V → Prop
  rev : ∀ {x y}, E x y → E y x
  tri : ∀ {x y z}, E x y → E y z → ¬ E x z
  meet : ∀ {x y u v}, x≠y → E x u → E y u → E x v → E y v → u=v

variable {V : Type} (G : Host V)

-- Forced return edges for two length-two pentagon orbits would
-- give two meetings for cells p02 and p20.
theorem block {p02 p13 p20 p31 : V} {j k : Nat}
    (rows : G.E p02 p13) (cols : G.E p20 p31)
    (ac : p02 ≠ p20) (bd : p13 ≠ p31)
    (r : 2 ≤ j) (s : 2 ≤ k)
    (one : j=2 → G.E p02 p31) (two : k=2 → G.E p20 p13) :
    3 ≤ j ∨ 3 ≤ k := by
  by_cases h : j=2
  · by_cases g : k=2
    · exact False.elim (bd (G.meet ac rows (two g) (one h) cols))
    · omega
  · omega

-- A ten-label return: the forward end must be the predecessor
-- of the first label in the ten-step cycle.
theorem closure {advance : V → V} (inj : ∀ a b, advance a=advance b → a=b)
    (along : ∀ a, G.E a (advance a))
    (a b c d e f g h i j : V)
    (ab : advance a=b) (bc : advance b=c) (cd : advance c=d)
    (de : advance d=e) (ef : advance e=f) (fg : advance f=g)
    (gh : advance g=h) (hi : advance h=i) (ij : advance i=j)
    (ret : advance (advance (advance (advance (advance
        (advance (advance (advance (advance (advance g)))))))))=g) :
    G.E j a := by
  rw [gh,hi,ij] at ret
  rw [← fg] at ret
  -- Cancel the six known steps leading up to g at the right.
  have r1 := inj _ _ ret
  rw [← ef] at r1
  have r2 := inj _ _ r1
  rw [← de] at r2
  have r3 := inj _ _ r2
  rw [← cd] at r3
  have r4 := inj _ _ r3
  rw [← bc] at r4
  have r5 := inj _ _ r4
  rw [← ab] at r5
  have r6 := inj _ _ r5
  exact r6 ▸ along j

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
  d : Int
deriving DecidableEq

def zero : Pay := ⟨0,0,0,0⟩
def add (u v : Pay) : Pay := ⟨u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d⟩
def le (u v : Pay) : Prop := u.a≤v.a ∧ u.b≤v.b ∧ u.c≤v.c ∧ u.d≤v.d
instance (u v : Pay) : Decidable (le u v) := by unfold le; infer_instance
def sum (vs : List Pay) : Pay := vs.foldr add zero

def score (u v w x y : Nat) : Pay :=
  match 16*u+8*v+4*w+2*x+y with
  | 0 => ⟨-4,-4,-4,-8⟩
  | 1 => ⟨-3,-3,-2,-8⟩
  | 2 => ⟨-4,-1,0,1⟩
  | 3 => ⟨-5,-2,-2,1⟩
  | 4 => ⟨0,0,0,-8⟩
  | 5 => ⟨3,1,0,-8⟩
  | 6 => ⟨3,2,1,1⟩
  | 7 => ⟨0,0,0,1⟩
  | 8 => ⟨-4,-1,0,1⟩
  | 9 => ⟨0,0,0,1⟩
  | 12 => ⟨3,2,1,1⟩
  | 13 => ⟨5,2,1,1⟩
  | 16 => ⟨-3,-3,-2,-8⟩
  | 17 => ⟨-2,-2,0,-8⟩
  | 18 => ⟨0,0,0,1⟩
  | 19 => ⟨1,0,-1,1⟩
  | 20 => ⟨3,1,0,-8⟩
  | 22 => ⟨5,2,1,1⟩
  | 24 => ⟨-5,-2,-2,1⟩
  | 25 => ⟨1,0,-1,1⟩
  | 28 => ⟨0,0,0,1⟩
  | _ => zero
namespace State
abbrev Mask := Fin 64
def bits (m : Mask) (i : Nat) : Nat := (m.val / (2^(i%6)))%2
def six := [0,1,2,3,4,5]
def count (m : Mask) := (six.map (bits m)).sum
def legal (m : Mask) : Bool :=
  let h := bits m
  decide (h 0+h 2+h 4≤2 ∧ h 1+h 3+h 5≤2)

def bill (m : Mask) : Pay :=
  let h := bits m
  sum (six.map fun i => if h i == 1 then
    score (h (i+1)) (h (i+2)) (h (i+3)) (h (i+4)) (h (i+5)) else zero)
def u (m : Mask) := 6-count m
def a (m : Mask) :=
  (six.map fun i => (1-bits m i)*(1-bits m (i+1))).sum
def adj (m : Mask) :=
  (six.map fun i => bits m i*bits m (i+1)).sum
def alt (m : Mask) : Nat :=
  if six.all (fun i => bits m i != bits m (i+1)) then 1 else 0
def demand (x y : Int) : Pay :=
  ⟨4*x+12-18*y,4*x-9*y,4*x-6-5*y,24-10*x⟩
theorem localScore : ∀ m : Mask, legal m=true →
    le (demand (u m) (a m)) (bill m) := by decide +kernel
theorem runs : ∀ m : Mask,
    count m ≤ 2+adj m+alt m ∧ (legal m=true → count m ≤ 2+adj m) ∧
    u m ≤ 2+a m+alt m ∧ 2*u m ≤ 6+a m ∧
    (legal m=true → u m ≤ 2+a m) := by decide +kernel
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
  | 0 => [⟨0,0,0,0⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 4 => [⟨-4,-4,-4,-8⟩,⟨-3,-3,-2,-8⟩,⟨-299,-300,-300,-299⟩,⟨-299,-300,-300,-299⟩,⟨-4,-1,0,1⟩,⟨0,0,0,1⟩,⟨-299,-300,-300,-299⟩,⟨-299,-300,-300,-299⟩,⟨-295,-298,-299,-299⟩,⟨-297,-299,-300,-299⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-297,-298,-299,-299⟩,⟨-295,-298,-299,-299⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 8 => [⟨-6,-6,-4,-16⟩,⟨-7,-7,-6,-16⟩,⟨-5,-5,-2,-16⟩,⟨-299,-300,-300,-299⟩,⟨-8,-5,-4,-7⟩,⟨-4,-4,-4,-7⟩,⟨-2,-3,-3,-7⟩,⟨-298,-300,-300,-298⟩,⟨3,1,0,-7⟩,⟨-1,0,0,-7⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨0,1,1,2⟩,⟨1,1,1,2⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 12 => [⟨-1,0,0,-6⟩,⟨-2,-1,-2,-6⟩,⟨0,0,-1,-6⟩,⟨-7,-7,-2,-24⟩,⟨-10,-7,-4,-15⟩,⟨-6,-6,-4,-15⟩,⟨-6,-7,-7,-15⟩,⟨-4,-5,-3,-15⟩,⟨6,3,2,3⟩,⟨0,1,1,3⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-2,-3,-3,-6⟩,⟨-3,-3,-3,-6⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 16 => [⟨2,2,2,4⟩,⟨1,1,0,4⟩,⟨1,1,0,4⟩,⟨-2,-2,-1,-14⟩,⟨-5,-1,0,-5⟩,⟨-1,0,0,-5⟩,⟨-1,-1,-3,-5⟩,⟨1,0,-2,-5⟩,⟨2,-1,-2,-5⟩,⟨-2,-3,-3,-5⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-4,-5,-3,-14⟩,⟨-5,-5,-3,-14⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 20 => [⟨-2,-2,-2,-4⟩,⟨-1,-1,0,-4⟩,⟨-1,-1,0,-4⟩,⟨-1,-1,0,-4⟩,⟨-2,1,2,5⟩,⟨2,2,2,5⟩,⟨2,1,-1,5⟩,⟨2,1,-1,5⟩,⟨4,1,0,-13⟩,⟨-2,0,0,-13⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨1,1,1,-4⟩,⟨0,1,1,-4⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 24 => [⟨0,0,0,-12⟩,⟨-1,-1,-2,-12⟩,⟨-1,0,0,-12⟩,⟨-3,-3,0,-12⟩,⟨-6,-3,-2,-3⟩,⟨-2,-2,-2,-3⟩,⟨0,-1,-1,-3⟩,⟨0,-1,-1,-3⟩,⟨5,3,2,-3⟩,⟨1,2,2,-3⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨2,3,3,6⟩,⟨3,3,3,6⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 28 => [⟨1,2,2,-2⟩,⟨0,1,0,-2⟩,⟨2,2,1,-2⟩,⟨-3,-2,0,-20⟩,⟨-4,-1,0,-11⟩,⟨0,0,0,-11⟩,⟨0,-1,-3,-11⟩,⟨0,0,-1,-11⟩,⟨8,5,4,7⟩,⟨2,3,3,7⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨0,-1,-1,-2⟩,⟨-1,-1,-1,-2⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 32 => [⟨4,4,4,8⟩,⟨3,3,2,8⟩,⟨3,3,2,8⟩,⟨0,0,1,-10⟩,⟨-3,1,2,-1⟩,⟨1,2,2,-1⟩,⟨1,1,-1,-1⟩,⟨3,2,0,-1⟩,⟨4,1,0,-1⟩,⟨0,0,0,-1⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨0,1,1,-10⟩,⟨1,1,1,-10⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 36 => [⟨0,0,0,0⟩,⟨1,1,2,0⟩,⟨1,1,2,0⟩,⟨1,1,2,0⟩,⟨0,3,4,9⟩,⟨4,4,4,9⟩,⟨4,3,1,9⟩,⟨4,3,1,9⟩,⟨6,3,2,-9⟩,⟨0,2,2,-9⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨3,3,3,0⟩,⟨2,3,3,0⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 1 => [⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨0,0,0,0⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 5 => [⟨-300,-300,-300,-299⟩,⟨-300,-300,-300,-299⟩,⟨-299,-300,-300,-299⟩,⟨-299,-300,-300,-299⟩,⟨-300,-300,-300,-299⟩,⟨-300,-300,-300,-299⟩,⟨-299,-300,-300,-299⟩,⟨-299,-300,-300,-299⟩,⟨0,0,0,-8⟩,⟨3,1,0,-8⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨3,2,1,1⟩,⟨5,2,1,1⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 9 => [⟨3,1,0,-7⟩,⟨-5,-2,-2,-7⟩,⟨4,1,-1,-7⟩,⟨-299,-300,-300,-299⟩,⟨-300,-300,-300,-298⟩,⟨-300,-300,-300,-298⟩,⟨-299,-300,-300,-298⟩,⟨-298,-300,-300,-298⟩,⟨10,4,2,2⟩,⟨3,2,1,2⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-297,-298,-299,-298⟩,⟨-295,-298,-299,-298⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 13 => [⟨6,3,2,3⟩,⟨5,2,0,3⟩,⟨4,2,0,3⟩,⟨2,-1,-1,-15⟩,⟨-1,0,0,-6⟩,⟨3,1,0,-6⟩,⟨-4,-2,-3,-6⟩,⟨5,1,-2,-6⟩,⟨-290,-296,-298,-297⟩,⟨-297,-298,-299,-297⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-297,-298,-299,-297⟩,⟨-295,-298,-299,-297⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 17 => [⟨2,-1,-2,-5⟩,⟨3,0,0,-5⟩,⟨3,0,0,-5⟩,⟨2,0,0,-5⟩,⟨2,2,2,4⟩,⟨6,3,2,4⟩,⟨6,2,-1,4⟩,⟨5,2,-1,4⟩,⟨8,2,0,-14⟩,⟨2,1,0,-14⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨5,2,1,-5⟩,⟨4,2,1,-5⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 21 => [⟨4,1,0,-13⟩,⟨3,0,-2,-13⟩,⟨3,1,0,-13⟩,⟨1,-2,0,-13⟩,⟨-2,-2,-2,-4⟩,⟨2,-1,-2,-4⟩,⟨4,0,-1,-4⟩,⟨4,0,-1,-4⟩,⟨9,4,2,-4⟩,⟨5,3,2,-4⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨6,4,3,5⟩,⟨7,4,3,5⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 25 => [⟨5,3,2,-3⟩,⟨4,2,0,-3⟩,⟨6,3,1,-3⟩,⟨1,-1,0,-21⟩,⟨0,0,0,-12⟩,⟨4,1,0,-12⟩,⟨4,0,-3,-12⟩,⟨4,1,-1,-12⟩,⟨12,6,4,6⟩,⟨6,4,3,6⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨4,0,-1,-3⟩,⟨3,0,-1,-3⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 29 => [⟨8,5,4,7⟩,⟨7,4,2,7⟩,⟨7,4,2,7⟩,⟨4,1,1,-11⟩,⟨1,2,2,-2⟩,⟨5,3,2,-2⟩,⟨5,2,-1,-2⟩,⟨7,3,0,-2⟩,⟨8,2,0,-2⟩,⟨4,1,0,-2⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨4,2,1,-11⟩,⟨5,2,1,-11⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 33 => [⟨4,1,0,-1⟩,⟨5,2,2,-1⟩,⟨5,2,2,-1⟩,⟨5,2,2,-1⟩,⟨4,4,4,8⟩,⟨8,5,4,8⟩,⟨8,4,1,8⟩,⟨8,4,1,8⟩,⟨10,4,2,-10⟩,⟨4,3,2,-10⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨7,4,3,-1⟩,⟨6,4,3,-1⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 37 => [⟨6,3,2,-9⟩,⟨5,2,0,-9⟩,⟨5,3,2,-9⟩,⟨3,0,2,-9⟩,⟨0,0,0,0⟩,⟨4,1,0,0⟩,⟨6,2,1,0⟩,⟨6,2,1,0⟩,⟨11,6,4,0⟩,⟨7,5,4,0⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨8,6,5,9⟩,⟨9,6,5,9⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 2 => [⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨0,0,0,0⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 6 => [⟨-4,-1,0,1⟩,⟨-5,-2,-2,1⟩,⟨-299,-300,-300,-299⟩,⟨-299,-300,-300,-299⟩,⟨-300,-300,-300,-299⟩,⟨-300,-300,-300,-299⟩,⟨-299,-300,-300,-299⟩,⟨-299,-300,-300,-299⟩,⟨-295,-298,-299,-299⟩,⟨-297,-299,-300,-299⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-297,-298,-299,-299⟩,⟨-295,-298,-299,-299⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 10 => [⟨-8,-5,-4,-7⟩,⟨-7,-4,-2,-7⟩,⟨-7,-4,-2,-7⟩,⟨-299,-300,-300,-299⟩,⟨-8,-2,0,2⟩,⟨-4,-1,0,2⟩,⟨-4,-2,-3,2⟩,⟨-298,-300,-300,-298⟩,⟨-290,-296,-298,-298⟩,⟨-297,-298,-299,-298⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-297,-298,-299,-298⟩,⟨-295,-298,-299,-298⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 14 => [⟨-10,-7,-4,-15⟩,⟨-11,-8,-6,-15⟩,⟨-9,-6,-2,-15⟩,⟨-9,-6,-2,-15⟩,⟨-12,-6,-4,-6⟩,⟨-8,-5,-4,-6⟩,⟨-6,-4,-3,-6⟩,⟨-6,-4,-3,-6⟩,⟨-1,0,0,-6⟩,⟨-5,-1,0,-6⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-4,0,1,3⟩,⟨-3,0,1,3⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 18 => [⟨-5,-1,0,-5⟩,⟨-6,-2,-2,-5⟩,⟨-4,-1,-1,-5⟩,⟨-11,-8,-2,-23⟩,⟨-14,-8,-4,-14⟩,⟨-10,-7,-4,-14⟩,⟨-10,-8,-7,-14⟩,⟨-8,-6,-3,-14⟩,⟨2,2,2,4⟩,⟨-4,0,1,4⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-6,-4,-3,-5⟩,⟨-7,-4,-3,-5⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 22 => [⟨-2,1,2,5⟩,⟨-3,0,0,5⟩,⟨-3,0,0,5⟩,⟨-6,-3,-1,-13⟩,⟨-9,-2,0,-4⟩,⟨-5,-1,0,-4⟩,⟨-5,-2,-3,-4⟩,⟨-3,-1,-2,-4⟩,⟨-2,-2,-2,-4⟩,⟨-6,-4,-3,-4⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-8,-6,-3,-13⟩,⟨-9,-6,-3,-13⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 26 => [⟨-6,-3,-2,-3⟩,⟨-5,-2,0,-3⟩,⟨-5,-2,0,-3⟩,⟨-5,-2,0,-3⟩,⟨-6,0,2,6⟩,⟨-2,1,2,6⟩,⟨-2,0,-1,6⟩,⟨-2,0,-1,6⟩,⟨0,0,0,-12⟩,⟨-6,-1,0,-12⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-3,0,1,-3⟩,⟨-4,0,1,-3⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 30 => [⟨-4,-1,0,-11⟩,⟨-5,-2,-2,-11⟩,⟨-5,-1,0,-11⟩,⟨-7,-4,0,-11⟩,⟨-10,-4,-2,-2⟩,⟨-6,-3,-2,-2⟩,⟨-4,-2,-1,-2⟩,⟨-4,-2,-1,-2⟩,⟨1,2,2,-2⟩,⟨-3,1,2,-2⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-2,2,3,7⟩,⟨-1,2,3,7⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 34 => [⟨-3,1,2,-1⟩,⟨-4,0,0,-1⟩,⟨-2,1,1,-1⟩,⟨-7,-3,0,-19⟩,⟨-8,-2,0,-10⟩,⟨-4,-1,0,-10⟩,⟨-4,-2,-3,-10⟩,⟨-4,-1,-1,-10⟩,⟨4,4,4,8⟩,⟨-2,2,3,8⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-4,-2,-1,-1⟩,⟨-5,-2,-1,-1⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 38 => [⟨0,3,4,9⟩,⟨-1,2,2,9⟩,⟨-1,2,2,9⟩,⟨-4,-1,1,-9⟩,⟨-7,0,2,0⟩,⟨-3,1,2,0⟩,⟨-3,0,-1,0⟩,⟨-1,1,0,0⟩,⟨0,0,0,0⟩,⟨-4,-1,0,0⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-4,0,1,-9⟩,⟨-3,0,1,-9⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 3 => [⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨0,0,0,0⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 7 => [⟨-300,-300,-300,-299⟩,⟨-300,-300,-300,-299⟩,⟨-299,-300,-300,-299⟩,⟨-299,-300,-300,-299⟩,⟨-300,-300,-300,-299⟩,⟨-300,-300,-300,-299⟩,⟨-299,-300,-300,-299⟩,⟨-299,-300,-300,-299⟩,⟨3,2,1,1⟩,⟨0,0,0,1⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-297,-298,-299,-299⟩,⟨-295,-298,-299,-299⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 11 => [⟨0,1,1,2⟩,⟨-2,0,-1,2⟩,⟨1,0,-1,2⟩,⟨-299,-300,-300,-299⟩,⟨-300,-300,-300,-298⟩,⟨-300,-300,-300,-298⟩,⟨-299,-300,-300,-298⟩,⟨-298,-300,-300,-298⟩,⟨-290,-296,-298,-298⟩,⟨-297,-298,-299,-298⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-297,-298,-299,-298⟩,⟨-295,-298,-299,-298⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 15 => [⟨-2,-3,-3,-6⟩,⟨-3,-2,-1,-6⟩,⟨-4,-2,-1,-6⟩,⟨-1,-2,-1,-6⟩,⟨-4,0,1,3⟩,⟨0,1,1,3⟩,⟨-1,0,-2,3⟩,⟨2,0,-2,3⟩,⟨-290,-296,-298,-297⟩,⟨-297,-298,-299,-297⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-297,-298,-299,-297⟩,⟨-295,-298,-299,-297⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 19 => [⟨-4,-5,-3,-14⟩,⟨-5,-6,-5,-14⟩,⟨-5,-4,-1,-14⟩,⟨-6,-4,-1,-14⟩,⟨-6,-4,-3,-5⟩,⟨-2,-3,-3,-5⟩,⟨-2,-2,-2,-5⟩,⟨-3,-2,-2,-5⟩,⟨5,2,1,-5⟩,⟨-1,1,1,-5⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨2,2,2,4⟩,⟨1,2,2,4⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 23 => [⟨1,1,1,-4⟩,⟨0,0,-1,-4⟩,⟨0,1,0,-4⟩,⟨-7,-6,-1,-22⟩,⟨-8,-6,-3,-13⟩,⟨-4,-5,-3,-13⟩,⟨-4,-6,-6,-13⟩,⟨-4,-4,-2,-13⟩,⟨6,4,3,5⟩,⟨2,2,2,5⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-2,-2,-2,-4⟩,⟨-1,-2,-2,-4⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 27 => [⟨2,3,3,6⟩,⟨1,2,1,6⟩,⟨3,2,1,6⟩,⟨-2,-1,0,-12⟩,⟨-3,0,1,-3⟩,⟨1,1,1,-3⟩,⟨1,0,-2,-3⟩,⟨1,1,-1,-3⟩,⟨4,0,-1,-3⟩,⟨-2,-2,-2,-3⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨-4,-4,-2,-12⟩,⟨-3,-4,-2,-12⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 31 => [⟨0,-1,-1,-2⟩,⟨-1,0,1,-2⟩,⟨-1,0,1,-2⟩,⟨1,0,1,-2⟩,⟨-2,2,3,7⟩,⟨2,3,3,7⟩,⟨2,2,0,7⟩,⟨4,2,0,7⟩,⟨4,2,1,-11⟩,⟨0,1,1,-11⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨1,2,2,-2⟩,⟨2,2,2,-2⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 35 => [⟨0,1,1,-10⟩,⟨-1,0,-1,-10⟩,⟨1,1,1,-10⟩,⟨-3,-2,1,-10⟩,⟨-4,-2,-1,-1⟩,⟨0,-1,-1,-1⟩,⟨0,0,0,-1⟩,⟨0,0,0,-1⟩,⟨7,4,3,-1⟩,⟨1,3,3,-1⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨4,4,4,8⟩,⟨3,4,4,8⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
  | 39 => [⟨3,3,3,0⟩,⟨2,2,1,0⟩,⟨2,3,2,0⟩,⟨-1,-1,1,-18⟩,⟨-4,0,1,-9⟩,⟨0,1,1,-9⟩,⟨0,0,-2,-9⟩,⟨2,1,0,-9⟩,⟨8,6,5,9⟩,⟨4,4,4,9⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩,⟨0,0,0,0⟩,⟨1,0,0,0⟩,⟨-300,-300,-300,-300⟩,⟨-300,-300,-300,-300⟩]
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


namespace Tail
-- From a selected alternating window to the next one, the common
-- child would need two different periods. With a gap the middle
-- has two adjacent pairs of period four.
theorem conflict {b c d e f u v : Nat}
    (left : b=4 ∧ c=4 ∧ d≠4 ∧ e=4 ∧ f≠4)
    (right : c=4 ∧ u=4 ∧ e≠4 ∧ f=4 ∧ v≠4) : False :=
  right.2.2.1 left.2.2.2.1

theorem middle {b c d e f g h j l : Nat}
    (left : b=4 ∧ c=4 ∧ d≠4 ∧ e=4 ∧ f≠4)
    (right : g=4 ∧ h=4 ∧ f≠4 ∧ j=4 ∧ l≠4) :
    c=4 ∧ j=4 ∧ f≠4 ∧ e=4 ∧ g=4 :=
  ⟨left.2.1,right.2.2.2.1,left.2.2.2.2,left.2.2.2.1,right.1⟩

theorem exclusive {X Q : Type} (owner : Q → X) (x y : X) (p q : Q)
    (ne : x≠y) (xp : owner p=x) (xq : owner q=x)
    (other : owner p=y ∨ owner q=y) : False := by
  rcases other with h|h
  · exact ne (xp.symm.trans h)
  · exact ne (xq.symm.trans h)

-- Read cyclic indicator triples. The first pair precedes the walk,
-- the second pair follows it. Count starts of marks and of two-gaps.
inductive Path (a b : Nat) : Nat → Nat → Nat → Nat → Nat → Prop where
  | empty : Path a b a b 0 0 0
  | step {c d n z g} (p : Path a b c d n z g) (e : Nat)
      (i : c+d ≤ 1) (j : d+e ≤ 1) :
      Path a b d e (n+1) (z+c) (g+c*e)

theorem scan {a b c d n z g : Nat} (p : Path a b c d n z g) :
    2*z+c ≤ n+a ∧ 3*z+2*c+d ≤ n+g+2*a+b := by
  induction p with
  | empty => omega
  | @step c d n z g p e i j ih =>
    have t : c+d+e ≤ 1+c*e := by
      by_cases h : c=0
      · simp [h]; omega
      · have k : c=1 := by omega
        rw [k, Nat.one_mul]; omega
    omega

-- Three-bit memory for the retained starts, counted in their own
-- cyclic order. A new four-window admits at most one retained start.
inductive Sparse (a b c : Nat) : Nat → Nat → Nat → Nat → Nat → Prop where
  | empty : Sparse a b c a b c 0 0
  | step {d e f n r} (p : Sparse a b c d e f n r) (g : Nat)
      (ok : d+e+f+g ≤ 1) : Sparse a b c e f g (n+1) (r+d)

theorem spacing {a b c d e f n r : Nat} (p : Sparse a b c d e f n r) :
    4*r+3*d+2*e+f ≤ n+3*a+2*b+c := by
  induction p <;> omega

-- Overlapping clean alternating starts determine these middle colours.
def clean (a b c d e : Nat) : Prop :=
  a=4 ∧ b=3 ∧ c=4 ∧ d=3 ∧ e=4

theorem gapTwo {a b c d e f g h i : Nat}
    (l : clean a b c d e) (r : clean f d g h i) :
    e=4 ∧ g=4 ∧ d=3 ∧ c=4 ∧ f=4 :=
  ⟨l.2.2.2.2,r.2.2.1,l.2.2.2.1,l.2.2.1,r.1⟩

theorem gapThree {a b c d e f g h i j : Nat}
    (l : clean a b c d e) (r : clean f g h i j) :
    e=4 ∧ g=3 ∧ d=3 ∧ c=4 :=
  ⟨l.2.2.2.2,r.2.1,l.2.2.2.1,l.2.2.1⟩


structure Orbit where
  k : Nat
  big : 5≤k
  z : Nat
  g : Nat
  a : Nat
  b : Nat
  keep : Nat
  d : Nat
  e : Nat
  f : Nat
  sparse : Sparse d e f d e f (3*k) keep
  loop : Path a b a b (3*k) z g

def size (t : Orbit) := 3*t.k
def five (t : Orbit) := if t.k=5 then 15 else 0
theorem limits (t : Orbit) :
    2*t.z ≤ size t ∧ 3*t.z ≤ size t+t.g ∧
    30*t.z+five t ≤ 15*size t ∧ (t.k=5 → t.z≤7) := by
  have h := scan t.loop
  unfold size five
  split <;> omega

def V (ts : List Orbit) := (ts.map size).sum
def F (ts : List Orbit) := (ts.map five).sum
def Z (ts : List Orbit) := (ts.map Orbit.z).sum
def G (ts : List Orbit) := (ts.map Orbit.g).sum
theorem collect (ts : List Orbit) :
    30*Z ts + F ts ≤ 15*V ts ∧ 3*Z ts ≤ V ts + G ts := by
  induction ts with
  | nil => decide
  | cons t ts ih =>
    have h := limits t
    simp only [Z,G,F,V,List.map_cons,List.sum_cons] at *
    omega

def rem4 (t : Orbit) := size t % 4
def O (ts : List Orbit) := (ts.map rem4).sum
def K (ts : List Orbit) := (ts.map Orbit.keep).sum

theorem floorFour (t : Orbit) :
    4*t.keep+rem4 t≤size t ∧ five t≤5*rem4 t ∧ (t.k=5 → t.keep≤3) := by
  have h := spacing t.sparse
  unfold rem4 size five
  split <;> omega

theorem pack (ts : List Orbit) : 4*K ts+O ts≤V ts ∧ F ts≤5*O ts := by
  induction ts with
  | nil => decide
  | cons t ts ih =>
    have h := floorFour t
    simp only [K,O,V,F,List.map_cons,List.sum_cons] at *
    omega
end Tail

namespace Ledger
structure Row where
  m : State.Mask
  w : State.Mask
  good : State.legal m=true

def U (rs : List Row) := (rs.map fun r => State.u r.m).sum
def A (rs : List Row) := (rs.map fun r => State.a r.m).sum
def W (rs : List Row) := (rs.map fun r => State.count r.w).sum
def Z (rs : List Row) := (rs.map fun r => State.alt r.w).sum
def A44 (rs : List Row) := (rs.map fun r => State.adj r.w).sum
def A33 (rs : List Row) := (rs.map fun r => State.adj r.m).sum
def dues (rs : List Row) := sum (rs.map fun r => State.bill r.m)
def paid (ts : List Track.Ring) := sum (ts.map fun t => sum t.values)

theorem under (rs : List Row) :
    4*(U rs:Int)+12*rs.length-18*(A rs:Int)≤(dues rs).a ∧
    4*(U rs:Int)-9*(A rs:Int)≤(dues rs).b ∧
    4*(U rs:Int)-6*rs.length-5*(A rs:Int)≤(dues rs).c ∧
    24*(rs.length:Int)-10*(U rs:Int)≤(dues rs).d := by
  induction rs with
  | nil => decide
  | cons r rs ih =>
    have h := State.localScore _ r.good
    simp only [le,State.demand,U,A,dues,sum,List.map_cons,List.foldr_cons,
               List.sum_cons,List.length_cons,add] at *
    omega

theorem direct (rs : List Row) :
    U rs ≤ 2*rs.length+A rs ∧ 2*U rs ≤ 6*rs.length+A rs ∧
    4*rs.length ≤ U rs + A33 rs ∧ W rs ≤ 2*rs.length+A44 rs+Z rs := by
  induction rs with
  | nil => decide
  | cons r rs ih =>
    obtain ⟨_,i,_,j,k⟩ := State.runs r.m
    have m := i r.good
    have l := k r.good
    have f := (State.runs r.w).1
    simp only [U,A,W,Z,A33,A44,List.map_cons,List.sum_cons,List.length_cons,State.u] at *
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

theorem trade (d : Data) :
    2*U d.rs+6*d.rs.length ≤ 9*A d.rs ∧
    4*U d.rs ≤ 9*A d.rs ∧ 4*U d.rs ≤ 6*d.rs.length+5*A d.rs ∧
    12*d.rs.length ≤ 5*U d.rs ∧ 6*d.rs.length ≤ 5*A d.rs := by
  have i := under d.rs
  rw [d.same] at i
  have j := over d.ts
  simp only [le,zero] at j
  omega

-- Pair the 44 incidences, recording the lengths on both sides.
structure Pair where
  j : Nat
  k : Nat
  long : 3≤j ∨ 3≤k
def flag (n : Nat) := if 3≤n then 1 else 0
def J (ps : List Pair) := (ps.map fun p => flag p.j + flag p.k).sum
def double (ps : List Pair) := (ps.map fun p => flag p.j * flag p.k).sum
theorem paired (ps : List Pair) : J ps=ps.length+double ps := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have h := p.long
    have t : flag p.j + flag p.k = 1 + flag p.j * flag p.k := by
      unfold flag
      split <;> split <;> simp_all
    simp only [J,double,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

-- Counting identifications from a union of open components.
structure Family where
  d : Data
  ps : List Pair
  ts : List Tail.Orbit
  L : Nat
  mixed : Nat
  vv : Nat
  part : U d.rs=W d.rs+Tail.V ts
  paired44 : A44 d.rs=2*ps.length
  ends : A d.rs+mixed+vv=A44 d.rs+2*Tail.V ts
  disjoint : A33 d.rs + J ps ≤ L
  owners : Z d.rs=Tail.Z ts
  inject : 2*Tail.G ts ≤ A44 d.rs

def S (f : Family) := J f.ps + Tail.V f.ts
def loss (f : Family) := 2*double f.ps + f.mixed + f.vv

theorem balance (f : Family) : A f.d.rs + loss f=2*S f := by
  have h := paired f.ps
  have t := f.paired44
  have j := f.ends
  unfold S loss
  omega

theorem envelope (f : Family) :
    U f.d.rs+3*f.d.rs.length ≤ 9*S f ∧
    2*U f.d.rs ≤ 9*S f ∧
    2*U f.d.rs ≤ 3*f.d.rs.length+5*S f ∧
    U f.d.rs ≤ 2*f.d.rs.length+2*S f ∧
    U f.d.rs ≤ 3*f.d.rs.length+S f ∧
    6*f.d.rs.length+5*loss f ≤ 10*S f := by
  have h := trade f.d
  have i := direct f.d.rs
  have k := balance f
  omega

theorem gaps (f : Family) :
    30*U f.d.rs+Tail.F f.ts ≤
      60*f.d.rs.length+60*f.ps.length+45*Tail.V f.ts ∧
    3*U f.d.rs ≤ 6*f.d.rs.length+7*f.ps.length+4*Tail.V f.ts ∧
    6*f.d.rs.length+7*double f.ps+4*A33 f.d.rs ≤
      4*Tail.V f.ts+7*f.L := by
  have a := direct f.d.rs
  have b := Tail.collect f.ts
  have c := f.inject
  have e := f.owners
  have i := f.part
  have j := f.paired44
  have k := f.disjoint
  have l := paired f.ps
  omega

theorem copies (f : Family) (P : Nat)
    (allOpen : f.d.rs.length+10*P=2662660000) :
    15975960000 + 5*loss f ≤ 60*P+10*S f ∧
    15975960000 + 7*double f.ps + 4*A33 f.d.rs ≤ 60*P+4*Tail.V f.ts+7*f.L := by
  have a := envelope f
  have b := gaps f
  omega

theorem sufficient (f : Family) (P : Nat)
    (allOpen : f.d.rs.length+10*P=2662660000) :
    (S f ≤ 1420085333 → U f.d.rs < 6390384000) ∧
    ((U f.d.rs < 6390384000 ∨ S f < 1597596000 ∨
       4*Tail.V f.ts+7*f.L < 15975960000) → 0<P) := by
  have a := envelope f
  have b := copies f P allOpen
  have c := trade f.d
  omega

theorem necessary (f : Family) (np : f.d.rs.length=2662660000) :
    3195192000 ≤ A f.d.rs ∧ 1597596000 ≤ S f ∧
    6390384000 ≤ U f.d.rs ∧
    (f.L=871416000 → 9876048000 + 7*double f.ps+4*A33 f.d.rs ≤
      4*Tail.V f.ts ∧ 2469012000 ≤ Tail.V f.ts) := by
  have a := envelope f
  have b := gaps f
  have c := trade f.d
  omega

-- Loads on a state according to the first intervening window.
-- The natural number q is the number of deleted starts charged here.
namespace Local
-- Three for period 3, four for period 4, high for every larger period.
inductive C where
  | three | four | high
deriving DecidableEq
open C
structure Word where
  x : C
  a : C
  b : C
  c : C
  d : C
  e : C

def rot (w : Word) : Word := ⟨w.a,w.b,w.c,w.d,w.e,w.x⟩
def over6 (p : Word → Nat) (w : Word) : Nat :=
  let t := rot w
  let u := rot t
  let v := rot u
  let y := rot v
  p w+p t+p u+p v+p y+p (rot y)
def marked := over6 fun w => if w.x=three then 1 else 0
def adjacent := over6 fun w => if w.x=three ∧ w.a=three then 1 else 0
def hit (w : Word) : Nat :=
  if w.x=high ∧ w.a=four ∧ w.e=four ∧ w.b=four ∧ w.c=three ∧ w.d=four then 1
  else if w.x=high ∧ w.a=four ∧ w.b=three ∧ w.c=three ∧ w.d=four then 1
  else if w.x=high ∧ w.e=four ∧ w.d=three ∧ w.c=three ∧ w.b=four then 1
  else 0
def poor (w : Word) : Nat :=
  if marked w≤1 ∧ over6 (fun t => if (t.x=four ↔ t.a=four) then 1 else 0) w=0
  then 1 else 0
def maxLoad (w : Word) := poor w+over6 hit w
def ok (w : Word) : Prop :=
  ¬(w.x=three ∧ w.b=three ∧ w.d=three) ∧ ¬(w.a=three ∧ w.c=three ∧ w.e=three)
instance (w : Word) : Decidable (ok w) := by unfold ok; infer_instance
def safe (x a b c d e : C) : Bool :=
  let w : Word := ⟨x,a,b,c,d,e⟩
  decide (ok w → marked w + maxLoad w ≤ 2+2*adjacent w)
def all3 (f : C → Bool) : Bool := f three && f four && f high
theorem every : (all3 fun x => all3 fun a => all3 fun b => all3 fun c =>
    all3 fun d => all3 fun e => safe x a b c d e)=true := by
  decide +kernel

theorem extract (f : C → Bool) (t : all3 f=true) (i : C) : f i=true := by
  simp only [all3,Bool.and_eq_true] at t
  cases i
  · exact t.1.1
  · exact t.1.2
  · exact t.2

theorem capacity (w : Word) (h : ok w) {q : Nat} (hc : q≤maxLoad w) :
    marked w+q≤2+2*adjacent w := by
  have t := extract _ (extract _ (extract _ (extract _ (extract _
    (extract _ every w.x) w.a) w.b) w.c) w.d) w.e
  change decide (ok w → marked w+maxLoad w≤2+2*adjacent w)=true at t
  exact Nat.le_trans (Nat.add_le_add_left hc _) (of_decide_eq_true t h)
end Local

inductive Receiving : List Row → Nat → Prop where
  | nil : Receiving [] 0
  | cons {rs z q} (r : Row) (tail : Receiving rs z) (w : Local.Word)
      (ok : Local.ok w) (mc : Local.marked w=State.count r.m)
      (ac : Local.adjacent w=State.adj r.m) (load : q≤Local.maxLoad w) :
      Receiving (r::rs) (z+q)

theorem room {rs n} (h : Receiving rs n) :
    4*rs.length+n ≤ U rs+2*A33 rs := by
  induction h with
  | nil => simp
  | cons r _ w ok mc ac load ih =>
    have k := Local.capacity w ok load
    rw [mc,ac] at k
    simp only [U,A33,State.u,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

structure Packed extends Family where
  deleted : Nat
  loads : Receiving d.rs deleted
  partition : Z d.rs=deleted+Tail.K ts

theorem residue (p : Packed) :
    8*p.d.rs.length+Tail.O p.ts+8*double p.ps ≤ 8*p.L+5*Tail.V p.ts ∧
    40*p.d.rs.length+Tail.F p.ts+40*double p.ps ≤ 40*p.L+25*Tail.V p.ts := by
  have i := room p.loads
  have j := p.partition
  have k := Tail.pack p.ts
  have a := direct p.d.rs
  have b := p.part
  have c := p.paired44
  have d := p.disjoint
  have e := paired p.ps
  omega

theorem newBound (p : Packed) (P : Nat)
    (allOpen : p.d.rs.length+10*P=2662660000) :
    21301280000 + Tail.O p.ts + 8*double p.ps ≤ 80*P+8*p.L+5*Tail.V p.ts ∧
    (8*p.L+5*Tail.V p.ts < 21301280000+Tail.O p.ts+8*double p.ps → 0<P) := by
  have h := residue p
  omega

theorem minimal (p : Packed) (np : p.d.rs.length=2662660000)
    (ext : p.L=871416000) :
    2865990400≤Tail.V p.ts ∧
    71649760000+Tail.F p.ts+40*double p.ps≤25*Tail.V p.ts ∧
    (Tail.F p.ts=Tail.V p.ts → 2985406667≤Tail.V p.ts) := by
  have h := residue p
  omega

theorem fiveOnly (p : Packed) (np : p.d.rs.length=2662660000)
    (ext : p.L=871416000) (five : ∀ t ∈ p.ts, t.k=5) :
    199027112 ≤ p.ts.length ∧ 2985406680 ≤ Tail.V p.ts := by
  have aux : ∀ ts : List Tail.Orbit, (∀ t ∈ ts, t.k=5) →
      Tail.V ts=15*ts.length ∧ Tail.F ts=Tail.V ts := by
    intro ts
    induction ts with
    | nil => intro; decide
    | cons t ts ih =>
      intro h
      have b := h t (by simp)
      have a := ih (fun q u => h q (by simp [u]))
      simp only [Tail.V,Tail.size,Tail.F,Tail.five,List.map_cons,List.sum_cons,
        List.length_cons,b,if_true] at *
      omega
  have b := aux p.ts five
  have h := (minimal p np ext).2.2 b.2
  omega
end Ledger

end S882

#print axioms S882.Geometry.block
#print axioms S882.Geometry.closure
#print axioms S882.Geometry.noFour
#print axioms S882.State.localScore
#print axioms S882.State.runs
#print axioms S882.Track.ends
#print axioms S882.Track.step
#print axioms S882.Track.telescope
#print axioms S882.Track.period
#print axioms S882.Tail.conflict
#print axioms S882.Tail.middle
#print axioms S882.Tail.exclusive
#print axioms S882.Tail.scan
#print axioms S882.Tail.spacing
#print axioms S882.Tail.gapTwo
#print axioms S882.Tail.gapThree
#print axioms S882.Tail.limits
#print axioms S882.Tail.collect
#print axioms S882.Tail.floorFour
#print axioms S882.Tail.pack
#print axioms S882.Ledger.under
#print axioms S882.Ledger.direct
#print axioms S882.Ledger.over
#print axioms S882.Ledger.trade
#print axioms S882.Ledger.paired
#print axioms S882.Ledger.balance
#print axioms S882.Ledger.envelope
#print axioms S882.Ledger.gaps
#print axioms S882.Ledger.copies
#print axioms S882.Ledger.sufficient
#print axioms S882.Ledger.necessary
#print axioms S882.Ledger.Local.every
#print axioms S882.Ledger.Local.extract
#print axioms S882.Ledger.Local.capacity
#print axioms S882.Ledger.room
#print axioms S882.Ledger.residue
#print axioms S882.Ledger.newBound
#print axioms S882.Ledger.minimal
#print axioms S882.Ledger.fiveOnly
