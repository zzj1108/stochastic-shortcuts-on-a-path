import Reduction
import Join9
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Packed

def W9 : List Triple := [
  ((1,6), (1,7), (2,7)),
  ((0,6), (1,7), (2,7)),
  ((1,5), (1,7), (2,7)),
  ((0,7), (1,7), (3,7)),
  ((1,5), (1,7), (3,7)),
  ((0,7), (1,5), (3,7))]
def C9 : List Cert := [
  (⟨97,131,51⟩, ⟨92,130,53⟩, 2, 1)]

theorem realized9 : witnesses 9 H9 W9 := by
  unfold witnesses legal ok
  decide +kernel

theorem cuts9 : reduceTo L9 H9 C9 := by
  unfold reduceTo cut
  decide +kernel

theorem hull9 : Hull 9 H9 :=
  of_data (by decide) census9 realized9 cuts9

theorem monotone9 : ordered H9 := by
  unfold ordered
  decide +kernel
theorem noReturn9 : ¬ returns 9 := no_return hull9 monotone9
end Packed
