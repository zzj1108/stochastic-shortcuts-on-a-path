import Reduction
import Join7
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Packed

def W7 : List Triple := [
  ((0,5), (1,5), (1,6)),
  ((0,4), (1,5), (1,6)),
  ((0,4), (0,5), (2,6))]
def C7 : List Cert := [
  ]

theorem realized7 : witnesses 7 H7 W7 := by
  unfold witnesses legal ok
  decide +kernel

theorem cuts7 : reduceTo L7 H7 C7 := by
  unfold reduceTo cut
  decide +kernel

theorem hull7 : Hull 7 H7 :=
  of_data (by decide) census7 realized7 cuts7

theorem monotone7 : ordered H7 := by
  unfold ordered
  decide +kernel
theorem noReturn7 : ¬ returns 7 := no_return hull7 monotone7
end Packed
