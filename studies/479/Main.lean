import Std
namespace Study479

def traceN : Nat → Nat
  | 0 => 2
  | 1 => 2
  | n+2 => 2 * traceN (n+1) + traceN n
theorem orbitCount : traceN 12=39202 ∧
    traceN 12 + traceN 6 + 2*traceN 4 + 2*traceN 3 + 2*traceN 2 + 4*traceN 1 =
    12*3293 := by decide
theorem contacts (t a b u v : Nat) (x : a+2*b≤12) (y : a+b=t)
    (z : v+3*t=72) (h : u+2*v+3*t+96=24*57) :
    t≤12 ∧ u=1128+3*t ∧ u+v+t=1200+t ∧ (t=12 → b=0) := by omega
theorem cells (z x y d : Nat) (a : z+x+y+d=12) (h : y=d) :
    x+2*y≤12 := by omega

-- audit
#print axioms orbitCount
#print axioms contacts
#print axioms cells
end Study479
