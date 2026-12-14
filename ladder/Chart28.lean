import Check
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
namespace Ladder
def f28 : Family := [(⟨40,0⟩,⟨280,1⟩)]
def a28 : Atlas := [
  (⟨40,0⟩,[(⟨40,0,0⟩,⟨0,-1,1,0⟩),(⟨160,0,1⟩,⟨0,-1,1,0⟩),(⟨280,0,1⟩,⟨320,-1,-1,2⟩),(⟨320,0,2⟩,⟨-240,-1,1,0⟩)]),
  (⟨160,0⟩,[(⟨120,1,1⟩,⟨0,-1,1,0⟩),(⟨280,0,1⟩,⟨240,1,-1,2⟩),(⟨320,0,2⟩,⟨-320,1,1,0⟩)]),
  (⟨280,1⟩,[(⟨280,0,1⟩,⟨0,-1,1,0⟩),(⟨320,0,2⟩,⟨0,-1,1,0⟩)]),
  (⟨320,2⟩,[(⟨320,0,2⟩,⟨0,-1,1,0⟩)])]
theorem cert28 : atlasEnd far 2 f28 start a28=true := by decide +kernel
theorem val28_3 : total 3 start a28=1093669452 := by decide +kernel
theorem val28_4 : total 4 start a28=2587365132 := by decide +kernel
theorem val28_5 : total 5 start a28=5047550412 := by decide +kernel
theorem val28_6 : total 6 start a28=8715377292 := by decide +kernel
end Ladder
