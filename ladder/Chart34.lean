import Check
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
namespace Ladder
def f34 : Family := [(⟨42,0⟩,⟨200,0⟩)]
def a34 : Atlas := [
  (⟨42,0⟩,[(⟨42,0,0⟩,⟨0,-1,1,0⟩),(⟨121,0,1⟩,⟨0,-1,1,0⟩),(⟨200,0,0⟩,⟨242,-1,-1,1⟩),(⟨320,0,2⟩,⟨-158,-1,1,1⟩)]),
  (⟨121,-1⟩,[(⟨79,1,1⟩,⟨0,-1,1,0⟩),(⟨200,0,0⟩,⟨158,1,-1,1⟩),(⟨320,0,2⟩,⟨-242,1,1,1⟩)]),
  (⟨121,0⟩,[(⟨200,0,0⟩,⟨0,-1,1,0⟩),(⟨320,0,2⟩,⟨-242,1,1,1⟩)]),
  (⟨200,0⟩,[(⟨200,0,0⟩,⟨0,-1,1,0⟩),(⟨320,0,2⟩,⟨0,-1,1,0⟩)]),
  (⟨320,2⟩,[(⟨320,0,2⟩,⟨0,-1,1,0⟩)])]
theorem cert34 : atlasEnd far 2 f34 start a34=true := by decide +kernel
theorem val34_3 : total 3 start a34=1140536460 := by decide +kernel
theorem val34_4 : total 4 start a34=2697618516 := by decide +kernel
theorem val34_5 : total 5 start a34=5261907192 := by decide +kernel
theorem val34_6 : total 6 start a34=9084655488 := by decide +kernel
end Ladder
