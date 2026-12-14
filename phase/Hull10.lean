import Reduction
import Join10
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Packed

def W10 : List Triple := [
  ((1,7), (1,8), (2,8)),
  ((1,5), (1,8), (2,8)),
  ((1,5), (1,8), (4,8))]
def C10 : List Cert := [
  (⟨152,179,65⟩, ⟨138,189,72⟩, 1, 1),
  (⟨152,179,65⟩, ⟨138,189,72⟩, 4, 5),
  (⟨152,179,65⟩, ⟨138,189,72⟩, 1, 1),
  (⟨152,179,65⟩, ⟨138,189,72⟩, 1, 1),
  (⟨152,179,65⟩, ⟨124,193,74⟩, 1, 1),
  (⟨138,189,72⟩, ⟨124,193,74⟩, 2, 1)]

theorem realized10 : witnesses 10 H10 W10 := by
  unfold witnesses legal ok
  decide +kernel

theorem cuts10 : reduceTo L10 H10 C10 := by
  unfold reduceTo cut
  decide +kernel

theorem hull10 : Hull 10 H10 :=
  of_data (by decide) census10 realized10 cuts10

theorem monotone10 : ordered H10 := by
  unfold ordered
  decide +kernel
theorem noReturn10 : ¬ returns 10 := no_return hull10 monotone10
end Packed
