import Check
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
namespace Ladder
def f44 : Family := [(⟨38,0⟩,⟨200,0⟩)]
def a44 : Atlas := [
  (⟨38,0⟩,[(⟨38,0,0⟩,⟨0,-1,1,0⟩),(⟨119,0,1⟩,⟨0,-1,1,0⟩),(⟨200,0,0⟩,⟨238,-1,-1,1⟩),(⟨320,0,2⟩,⟨-162,-1,1,1⟩)]),
  (⟨119,-1⟩,[(⟨81,1,1⟩,⟨0,-1,1,0⟩),(⟨200,0,0⟩,⟨162,1,-1,1⟩),(⟨320,0,2⟩,⟨-238,1,1,1⟩)]),
  (⟨119,0⟩,[(⟨200,0,0⟩,⟨0,-1,1,0⟩),(⟨320,0,2⟩,⟨-238,1,1,1⟩)]),
  (⟨200,0⟩,[(⟨200,0,0⟩,⟨0,-1,1,0⟩),(⟨320,0,2⟩,⟨0,-1,1,0⟩)]),
  (⟨320,2⟩,[(⟨320,0,2⟩,⟨0,-1,1,0⟩)])]
theorem cert44 : atlasEnd far 2 f44 start a44=true := by decide +kernel
theorem val44_3 : total 3 start a44=1146706344 := by decide +kernel
theorem val44_4 : total 4 start a44=2712274308 := by decide +kernel
theorem val44_5 : total 5 start a44=5290567932 := by decide +kernel
theorem val44_6 : total 6 start a44=9134222856 := by decide +kernel
end Ladder
