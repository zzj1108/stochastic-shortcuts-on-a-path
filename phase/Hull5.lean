import Reduction
import Join5
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Packed

def W5 : List Triple := [
  ((0,3), (0,4), (1,3))]
def C5 : List Cert := [
  ]

theorem realized5 : witnesses 5 H5 W5 := by
  unfold witnesses legal ok
  decide +kernel

theorem cuts5 : reduceTo L5 H5 C5 := by
  unfold reduceTo cut
  decide +kernel

theorem hull5 : Hull 5 H5 :=
  of_data (by decide) census5 realized5 cuts5

theorem monotone5 : ordered H5 := by
  unfold ordered
  decide +kernel
theorem noReturn5 : ¬ returns 5 := no_return hull5 monotone5
end Packed
