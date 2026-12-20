import Std
namespace PlaneGap
def good (r h : Nat) : Bool :=
  let a := r%8
  let s := (r+7*h)/8
  decide (s≤57 ∧ r≥49+s ∧ (s=57 ∨ h≤49) ∧ 64*h≤s*(h+7) ∧
    16*h≤2*s+h*(h-1) ∧ h+7*a≤64)
def candidates (r : Nat) :=
  ((List.range 8).map fun i => r%8+8*i).filter fun h => h≤57 && good r h
def passes (r : Nat) : Bool :=
  let l := candidates r
  let a := l.headD 58
  let b := l.getLast?.getD 0
  decide (a≤8 ∧ 8≤b ∧ 50*(r%8)≤r ∧
    (l.length>2 ∨ 64*r+400*a*b=(a+b)*8*r))
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
theorem sieve : ((List.range 175).map (· + 58)).filter passes = [225,232] := by decide +kernel
theorem boundary (a b c d : Nat) (n : a+b+c+d=400)
 (u : a+9*b+25*c+33*d=8*225) (v : a+81*b+625*c+1089*d=64*225) :
 b=175 ∧ c=0 ∧ d=0 := by omega
theorem residue (s h r : Nat) (eq : 8*s=r+7*h) : h%8=r%8 := by omega
#print axioms sieve
#print axioms boundary
#print axioms residue
end PlaneGap
