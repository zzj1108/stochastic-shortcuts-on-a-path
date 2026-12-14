import Reduction
import Join4
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Packed

def W4 : List Triple := [
  ((0,2), (0,3), (1,3))]
def C4 : List Cert := [
  ]

theorem realized4 : witnesses 4 H4 W4 := by
  unfold witnesses legal ok
  decide +kernel

theorem cuts4 : reduceTo L4 H4 C4 := by
  unfold reduceTo cut
  decide +kernel

theorem hull4 : Hull 4 H4 :=
  of_data (by decide) census4 realized4 cuts4

theorem monotone4 : ordered H4 := by
  unfold ordered
  decide +kernel
theorem noReturn4 : ¬ returns 4 := no_return hull4 monotone4
end Packed
