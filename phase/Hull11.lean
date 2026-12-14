import Reduction
import Join11
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Packed

def W11 : List Triple := [
  ((1,8), (1,9), (2,8)),
  ((1,8), (2,8), (2,9)),
  ((1,7), (2,8), (2,9)),
  ((1,7), (1,9), (3,9)),
  ((1,6), (1,9), (3,9)),
  ((1,6), (1,9), (4,9))]
def C11 : List Cert := [
  (⟨206,240,86⟩, ⟨203,247,90⟩, 1, 2),
  (⟨203,247,90⟩, ⟨199,254,96⟩, 1, 2),
  (⟨199,254,96⟩, ⟨188,259,100⟩, 1, 1),
  (⟨207,236,84⟩, ⟨188,259,100⟩, 1, 1),
  (⟨207,236,84⟩, ⟨177,258,103⟩, 1, 1),
  (⟨207,236,84⟩, ⟨188,259,100⟩, 1, 1)]

theorem realized11 : witnesses 11 H11 W11 := by
  unfold witnesses legal ok
  decide +kernel

theorem cuts11 : reduceTo L11 H11 C11 := by
  unfold reduceTo cut
  decide +kernel

theorem hull11 : Hull 11 H11 :=
  of_data (by decide) census11 realized11 cuts11

theorem monotone11 : ordered H11 := by
  unfold ordered
  decide +kernel
theorem noReturn11 : ¬ returns 11 := no_return hull11 monotone11
end Packed
