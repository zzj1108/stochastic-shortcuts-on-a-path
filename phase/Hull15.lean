import Reduction
import Join15
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Packed

def W15 : List Triple := [
  ((2,11), (2,12), (3,11)),
  ((2,10), (2,12), (3,12)),
  ((2,10), (2,12), (4,12)),
  ((2,9), (2,12), (4,12)),
  ((1,9), (1,12), (4,12)),
  ((2,9), (2,12), (5,12)),
  ((1,9), (1,12), (5,12)),
  ((1,9), (1,13), (5,13)),
  ((1,8), (1,13), (5,12))]
def C15 : List Cert := [
  (⟨568,626,219⟩, ⟨561,657,236⟩, 2, 9),
  (⟨568,626,219⟩, ⟨561,657,236⟩, 1, 3),
  (⟨568,626,219⟩, ⟨561,657,236⟩, 1, 3),
  (⟨561,657,236⟩, ⟨537,691,261⟩, 1, 2),
  (⟨555,671,247⟩, ⟨537,691,261⟩, 2, 3),
  (⟨537,691,261⟩, ⟨523,702,272⟩, 1, 1),
  (⟨537,691,261⟩, ⟨523,702,272⟩, 1, 1),
  (⟨537,691,261⟩, ⟨523,702,272⟩, 1, 1),
  (⟨505,706,277⟩, ⟨496,707,278⟩, 5, 2),
  (⟨537,691,261⟩, ⟨505,706,277⟩, 1, 1),
  (⟨537,691,261⟩, ⟨496,707,278⟩, 1, 1),
  (⟨555,671,247⟩, ⟨505,706,277⟩, 1, 1),
  (⟨523,702,272⟩, ⟨496,707,278⟩, 2, 1),
  (⟨561,657,236⟩, ⟨496,707,278⟩, 1, 1),
  (⟨561,657,236⟩, ⟨505,706,277⟩, 1, 1),
  (⟨561,657,236⟩, ⟨523,702,272⟩, 1, 1),
  (⟨561,657,236⟩, ⟨496,707,278⟩, 1, 1),
  (⟨561,657,236⟩, ⟨505,706,277⟩, 1, 1)]

theorem realized15 : witnesses 15 H15 W15 := by
  unfold witnesses legal ok
  decide +kernel

theorem cuts15 : reduceTo L15 H15 C15 := by
  unfold reduceTo cut
  decide +kernel

theorem hull15 : Hull 15 H15 :=
  of_data (by decide) census15 realized15 cuts15

theorem monotone15 : ordered H15 := by
  unfold ordered
  decide +kernel
theorem noReturn15 : ¬ returns 15 := no_return hull15 monotone15
end Packed
