import Boxes
set_option autoImplicit false
namespace Packed.Fast

def key (e : Edge) := 10*(e.1/4)+e.2/4
def rank (i : Nat) := i/10+i%10
def idx (e : Edge) := key e*1600+40*e.1+e.2
def base (k : Nat) : Edge := (4*(k/10),4*(k%10))
def choices (i : Nat) := ((List.range 100).filter (fun j => (i≤j && j/10 ≤ j%10)))
def tails (i j : Nat) := (choices j).filter (fun k => rank i + rank j + rank k ≤ 27)

def weigh (v : P) (a b : Nat) :=
  Nat.add (Nat.add (Nat.mul 16 v.s) (Nat.mul a v.t)) (Nat.mul b v.u)
def test (v : P) := Nat.blt (weigh v 100 625) 5685221 &&
   Nat.blt (weigh v 36 81) 1252485 && Nat.blt (weigh v 68 225) 2663861

abbrev Triple := Edge × Edge × Edge
def exceptions : List Triple := [
  ((4,23),(4,34),(15,34)),
  ((5,23),(5,34),(14,34)),
  ((5,23),(5,34),(15,34)),
  ((5,24),(5,34),(14,34)),
  ((5,25),(5,34),(15,34))]

def left (d : Nat) (e : Edge) : List Edge := [e,(Nat.add e.1 d,e.2)]
def right (d : Nat) (e : Edge) : List Edge := [e,(e.1,Nat.add e.2 d)]
def children (s : Edge → List Edge) (check : Edge → Edge → Edge → Bool) (e f g : Edge) :=
  (s e).all fun a => (s f).all fun b => (s g).all fun c => check a b c

def leaf (e f g : Edge) := test (upper 0 0 e f g) || decide ((e,f,g)∈exceptions)
def halfRow (e f g : Edge) := test (upper 0 1 e f g) || children (right 1) leaf e f g
def pairBox (e f g : Edge) := test (upper 1 1 e f g) || children (left 1) halfRow e f g
def thickRow (e f g : Edge) := test (upper 1 2 e f g) || children (right 2) pairBox e f g
def topBox (e f g : Edge) := test (upper 2 2 e f g) || children (left 2) thickRow e f g
def run (i j k : Nat) := topBox (base i) (base j) (base k)
def part (i j start count : Nat) := ((tails i j).drop start |>.take count).all (run i j)
def band (i start count : Nat) :=
  ((choices i).drop start |>.take count).all fun j => (tails i j).all (run i j)

end Packed.Fast
