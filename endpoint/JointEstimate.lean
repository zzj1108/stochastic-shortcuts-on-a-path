import SumBridge
import RouteZones
set_option autoImplicit false
namespace PathLaw
open Shortcuts
variable {n : Nat}
/-- Integer error bound, uniform in all four displacements. -/
theorem joint_estimate {l m r h : Nat} (a b c d : Fin n)
    (hn : n=l+2*m+r) (ha : close h l a.val) (hc : close h l c.val)
    (hb : close h (l+2*m) b.val) (hd : close h (l+2*m) d.val)
    (hm : 10*h+10≤m) :
    let Y := profile (a,b) (c,d)
    let V := volume l m r a.val b.val c.val d.val
    4*Y.joint ≤ 2*Y.solo+V+charge h n ∧ 2*Y.solo+V≤4*Y.joint+charge h n := by
  refine sum_estimate a b c d hn ha hc hb hd ?_
  intro x y g
  exact exact_region a b c d x y ha hc hb hd hm g
#print axioms joint_estimate
end PathLaw
