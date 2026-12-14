import Reduction
import Join12
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Packed

def W12 : List Triple := [
  ((1,9), (2,9), (2,10)),
  ((1,9), (2,9), (3,9)),
  ((1,8), (2,10), (3,9)),
  ((1,7), (1,10), (3,9)),
  ((1,7), (1,10), (4,10))]
def C12 : List Cert := [
  (⟨273,319,116⟩, ⟨267,327,121⟩, 1, 1),
  (⟨276,314,112⟩, ⟨267,327,121⟩, 1, 2),
  (⟨267,327,121⟩, ⟨256,338,132⟩, 1, 1),
  (⟨267,327,121⟩, ⟨256,338,132⟩, 2, 3),
  (⟨267,327,121⟩, ⟨256,338,132⟩, 1, 1),
  (⟨267,327,121⟩, ⟨256,338,132⟩, 2, 3),
  (⟨276,314,112⟩, ⟨256,338,132⟩, 1, 2),
  (⟨256,338,132⟩, ⟨246,350,137⟩, 2, 3)]

theorem realized12 : witnesses 12 H12 W12 := by
  unfold witnesses legal ok
  decide +kernel

theorem cuts12 : reduceTo L12 H12 C12 := by
  unfold reduceTo cut
  decide +kernel

theorem hull12 : Hull 12 H12 :=
  of_data (by decide) census12 realized12 cuts12

theorem monotone12 : ordered H12 := by
  unfold ordered
  decide +kernel
theorem noReturn12 : ¬ returns 12 := no_return hull12 monotone12
end Packed
