import PairSites
set_option autoImplicit false
set_option maxHeartbeats 30000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d s x y : ℝ} {m : D}

def tollOut (a c d s : ℝ) := (24*a*c + 24*a*d - 48*a - 9*c^2 - 6*c*d - 15*c*s + 12*c - 9*d^2 - 9*d*s + 12*d + 5*s^2 + 18*s)/12
def tollIn (a c d s : ℝ) := (-12*a*c - 12*a*d + 24*a + 3*c^2 + 6*c*d - 3*c*s - 12*c - 9*d^2 + 3*d*s + 12*d + 9*s^2 - 6*s)/12
end
end LimitPath
