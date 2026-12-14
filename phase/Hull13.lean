import Reduction
import Join13
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Packed

def W13 : List Triple := [
  ((1,10), (2,10), (3,10)),
  ((1,9), (2,10), (3,10)),
  ((1,9), (2,10), (3,11)),
  ((1,10), (2,10), (4,10)),
  ((1,8), (1,11), (4,11))]
def C13 : List Cert := [
  (⟨352,420,150⟩, ⟨346,428,159⟩, 1, 1),
  (⟨346,428,159⟩, ⟨346,428,159⟩, 1, 1),
  (⟨346,428,159⟩, ⟨322,444,176⟩, 1, 1),
  (⟨346,428,159⟩, ⟨322,444,176⟩, 4, 5),
  (⟨346,428,159⟩, ⟨322,444,176⟩, 1, 1),
  (⟨346,428,159⟩, ⟨322,444,176⟩, 1, 1),
  (⟨346,428,159⟩, ⟨322,444,176⟩, 3, 4),
  (⟨346,428,159⟩, ⟨322,444,176⟩, 1, 1),
  (⟨346,428,159⟩, ⟨322,444,176⟩, 1, 1),
  (⟨354,408,146⟩, ⟨322,444,176⟩, 1, 2),
  (⟨352,420,150⟩, ⟨322,444,176⟩, 2, 3),
  (⟨354,408,146⟩, ⟨322,444,176⟩, 1, 2),
  (⟨322,444,176⟩, ⟨322,444,176⟩, 1, 1),
  (⟨322,444,176⟩, ⟨322,444,176⟩, 3, 1),
  (⟨322,444,176⟩, ⟨322,444,176⟩, 2, 1),
  (⟨354,408,146⟩, ⟨322,444,176⟩, 1, 1)]

theorem realized13 : witnesses 13 H13 W13 := by
  unfold witnesses legal ok
  decide +kernel

theorem cuts13 : reduceTo L13 H13 C13 := by
  unfold reduceTo cut
  decide +kernel

theorem hull13 : Hull 13 H13 :=
  of_data (by decide) census13 realized13 cuts13

theorem monotone13 : ordered H13 := by
  unfold ordered
  decide +kernel
theorem noReturn13 : ¬ returns 13 := no_return hull13 monotone13
end Packed
