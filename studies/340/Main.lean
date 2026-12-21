import Std
namespace Study340
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
def sign (w i j : Nat) : Bool :=
 let a := min i j
 let b := max i j
 if a=0 ∨ a=b then false else w.testBit ((b-1)*(b-2)/2+(a-1))
def same (w i j : Nat) : Bool :=
 ((List.range 5).filter fun k =>
    (sign w i j ^^ sign w j k ^^ sign w k i)).length == 2
def passes (w : Nat) : Bool :=
 (List.range 5).all fun i => (List.range 5).all fun j =>
  i==j || i==0 || j==0 || (same w i j == (same w 0 i == same w 0 j))
theorem noPattern : (List.range 64).filter passes = [] := by decide +kernel
theorem split (t r : Nat) (u : t≤4) (v : r≤3) (l : 13≤13*t+r)
 (h : 13*t+r≤43) (m : (13*t+r)%3=1) : (r=2 ↔ t%2=0) := by
 have a : t=1 ∨ t=2 ∨ t=3 := by omega
 rcases a with a|a|a <;> subst t <;> omega
theorem distance (d b : Nat) (h : b=d-2 ∨ b=55-d)
 (p : 13≤b) (q : b≤43) : 12≤d := by omega
theorem five (total : Nat) (lo : 10*12≤total) (hi : total≤18*6) : False := by omega
theorem repeat13 (b d : Nat) (h : (b=d-2 ∧ d≤13) ∨ (b=55-d ∧ d≤11))
 (p : 13≤b) (q : b≤43) : False := by omega
theorem fixedPair (t b : Nat) (e : b=11*t) (l : 13≤b) (u : b≤43)
 (m : b%3=1) : b=22 := by omega
#print axioms noPattern
#print axioms split
#print axioms distance
#print axioms five
#print axioms repeat13
#print axioms fixedPair
end Study340
