import Reduction
import Join8
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Packed

def W8 : List Triple := [
  ((0,6), (1,6), (2,6)),
  ((0,4), (1,6), (2,6)),
  ((0,4), (1,6), (3,7))]
def C8 : List Cert := [
  (⟨70,87,33⟩, ⟨64,89,35⟩, 2, 1),
  (⟨70,87,33⟩, ⟨64,89,35⟩, 3, 2),
  (⟨64,89,35⟩, ⟨58,89,36⟩, 5, 2)]

theorem realized8 : witnesses 8 H8 W8 := by
  unfold witnesses legal ok
  decide +kernel

theorem cuts8 : reduceTo L8 H8 C8 := by
  unfold reduceTo cut
  decide +kernel

theorem hull8 : Hull 8 H8 :=
  of_data (by decide) census8 realized8 cuts8

theorem monotone8 : ordered H8 := by
  unfold ordered
  decide +kernel
theorem noReturn8 : ¬ returns 8 := no_return hull8 monotone8
end Packed
