import Tube18
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section

namespace Audit18
def spreadC19 := Cub.tri (.add (.var 1) (.var 5)) p7 p7
def fee19 (bad : Bool) : Cub :=
 if bad then .sc 10000000000 (.tri p7 p7 p7)
 else .add (.sc 6 penalty) (.sc 250000000000 spreadC19)
def aim19 (s t : Cub) (x y k : ℤ) (bad : Bool) : Cub :=
 .sc 1000000000000000000 (.add (.sc 1600000000
   (.add (.sc ((100-x)*(100-y)) s) (.add (.sc (50*(x+y)-x*y) t) (.sc (x*y) fuseC))))
   (.add (.sc (-k) (.tri p7 p7 p7)) (.sc (-1) (fee19 bad))))
theorem exact19 {v : V} {a : List Lin} {p : ProofSum} {e q : Cub}
 (eqn : test q (.add (p.out a) e) = true)
 (h0 : 0≤v 0) (h : ∀ l∈a, 0≤Lin.val v l) (he : e.val v=0) : 0 ≤ q.val v := by
 rw [equal v eqn, Cub.val,he,add_zero]
 exact p.pos h0 h
end Audit18
end
end LimitPath
