import Trade
import Repair
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
namespace Cut908
open Repair908 Trade908

-- A bit pattern on the eight seven-point classes.
def val (a i : Nat) := (a >>> i)%2
def vals (a : Nat) := (List.range 8).map (val a)
def balanced (a : Nat) := (vals a).sum=4
def profile (a : Nat) := (List.range 8).map fun i => (val a i+val a 0)%2
def aff (i : Nat) := (List.range 8).map (scalar i)
def pred (a : Nat) := (List.range 7).any fun i => profile a == aff (i+1)
def countCross (a b : Nat) := ((List.range 8).map
    (fun i => (val a i+val a (i ^^^ b))%2)).sum
def mixed (a : Nat) := ((List.range 8).filter fun b =>
    let k := countCross a b
    0<k && k<8).length

-- Establish this over only 256 masks.
theorem dichotomy :
    (List.range 256).all (fun a => decide ((vals a).sum≠4) ||
      pred a || decide (6≤mixed a))=true := by decide +kernel

def H := [[14,10,12,20],[14,26,10,6],[14,10,10,22],[14,10,24,8]]
def axes := [0,1,2,4]
def load (i : Nat) (h : List Nat) :=
  ((h.zip axes).map fun p => p.1 * scalar i p.2).sum
def score (i : Nat) :=
  let k := (axes.map (scalar i)).sum
  let best := ((ordered (H.map (load i))).reverse.take k).sum
  112*k-2*best
def minima := (List.range 7).map (fun i => score (i+1))
theorem numbers : H=matrix ∧ minima=[60,64,84,68,96,96,84] ∧
    minima.sum=552 := by
  rw [counts]
  decide +kernel

theorem rounded (errors a b c d e f g : Nat)
    (pa : 60≤a) (pb : 64≤b) (pc : 84≤c) (pd : 68≤d)
    (pe : 96≤e) (pf : 96≤f) (pg : 84≤g)
    (weight : a+b+c+d+e+f+g=4*errors) : 138≤errors := by omega

theorem attained : 4*56-(14+26+22+24)=138 := by decide

end Cut908

#print axioms Cut908.dichotomy
#print axioms Cut908.numbers
#print axioms Cut908.rounded
#print axioms Cut908.attained
