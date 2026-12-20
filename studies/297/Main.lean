import Std
namespace Pencils
def good (r h : Nat) : Bool :=
  let a := r%8
  let s := (r+7*h)/8
  decide (6*s+h*h≥33*h ∧ s≤57 ∧ r≥49+s ∧ (s=57 ∨ h≤49) ∧ 64*h≤s*(h+7) ∧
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
theorem sieve : ((List.range 10).map (· + 232)).filter passes = [232,233,240,241] := by decide +kernel
theorem low (a b c d : Nat) (n : a+b+c+d=400)
 (v : 8*b+24*c+32*d=8*240) (w : 64*b+576*c+1024*d=64*240) :
 a=160 ∧ b=240 ∧ c=0 ∧ d=0 := by omega
theorem impossible (x y z w t : Nat) (a : 8*x=160*4) (b : 4*y=160*30)
 (c : 3*z=160*18) (d : 2*w=160*5) (e : t≥240) (f : x+y+z+w+t≤2850) :
 False := by omega
#print axioms sieve
#print axioms low
#print axioms impossible
end Pencils
