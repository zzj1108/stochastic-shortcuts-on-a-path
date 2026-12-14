import Shortcuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Ladder
abbrev Edge := ℤ × ℤ
abbrev Net := List Edge

def dist : Net → ℤ → ℤ → ℤ
  | [],x,y => max (x-y) (y-x)
  | (a,b)::es,x,y => min (dist es x y)
       (min (dist es x a+1+dist es b y) (dist es x b+1+dist es a y))

structure Line where
  k : ℤ
  c : ℤ
  deriving DecidableEq
structure Cut where
  k : ℤ
  x : ℤ
  c : ℤ
  deriving DecidableEq
structure Form where
  k : ℤ
  x : ℤ
  y : ℤ
  c : ℤ
  deriving DecidableEq
def Line.atK (u : Line) (t : ℤ) := u.k*t+u.c
def Cut.atX (u : Cut) (t i : ℤ) := u.k*t+u.x*i+u.c
def Form.atXY (u : Form) (t i j : ℤ) := u.k*t+u.x*i+u.y*j+u.c
def embed (u : Line) : Form := ⟨u.k,0,0,u.c⟩
def X : Form := ⟨0,1,0,0⟩
def Y : Form := ⟨0,0,1,0⟩
def minus (a b : Form) : Form := ⟨a.k-b.k,a.x-b.x,a.y-b.y,a.c-b.c⟩
def join (a b : Form) : Form := ⟨a.k+b.k,a.x+b.x,a.y+b.y,a.c+1+b.c⟩
def ge (k : ℤ) (a : Line) := decide (0≤a.k) && decide (0≤a.atK k)
def lower (a b : Line) (u : Cut) : Line :=
  let l := if u.x<0 then b else a
  ⟨u.k+u.x*l.k,u.c+u.x*(if u.x<0 then l.c-1 else l.c)⟩
def lowY (c d : Cut) (u : Form) : Cut :=
  let l := if u.y<0 then d else c
  ⟨u.k+u.y*l.k,u.x+u.y*l.x,u.c+u.y*(if u.y<0 then l.c-1 else l.c)⟩
structure Region where
  start : ℤ
  a : Line
  b : Line
  c : Cut
  d : Cut
def le (r : Region) (a b : Form) :=
  ge r.start (lower r.a r.b (lowY r.c r.d (minus b a)))
def best (r : Region) (a b c : Form) : Option Form :=
  if le r a b && le r a c then some a else
  if le r b a && le r b c then some b else
  if le r c a && le r c b then some c else none
abbrev Family := List (Line × Line)
def net (l : Family) (k : ℤ) : Net := l.map (fun e=>(e.1.atK k,e.2.atK k))
def run (r : Region) : Family → Form → Form → Option Form
  | [],u,v => if le r u v then some (minus v u) else
              if le r v u then some (minus u v) else none
  | (a,b)::s,u,v => do
      let z ← run r s u v
      let l ← run r s u (embed a)
      let m ← run r s (embed b) v
      let g ← run r s u (embed b)
      let h ← run r s (embed a) v
      best r z (join l m) (join g h)
end Ladder
