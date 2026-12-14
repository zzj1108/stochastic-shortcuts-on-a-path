import Reduction
import Join6
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Packed

def W6 : List Triple := [
  ((0,4), (0,5), (1,5))]
def C6 : List Cert := [
  ]

theorem realized6 : witnesses 6 H6 W6 := by
  unfold witnesses legal ok
  decide +kernel

theorem cuts6 : reduceTo L6 H6 C6 := by
  unfold reduceTo cut
  decide +kernel

theorem hull6 : Hull 6 H6 :=
  of_data (by decide) census6 realized6 cuts6

theorem monotone6 : ordered H6 := by
  unfold ordered
  decide +kernel
theorem noReturn6 : ¬ returns 6 := no_return hull6 monotone6
end Packed
