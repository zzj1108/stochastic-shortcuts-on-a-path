import Check
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
namespace Ladder
def f14 : Family := [(⟨1,-1⟩,⟨5,0⟩),(⟨3,0⟩,⟨7,1⟩)]
def a14 : Atlas := [
  (⟨1,-1⟩,[(⟨1,0,-1⟩,⟨0,-1,1,0⟩),(⟨3,0,0⟩,⟨0,-1,1,0⟩),(⟨5,0,1⟩,⟨6,-1,-1,0⟩),(⟨7,0,1⟩,⟨-4,-1,1,0⟩),(⟨8,0,2⟩,⟨-4,-1,1,0⟩)]),
  (⟨3,0⟩,[(⟨3,0,0⟩,⟨0,-1,1,0⟩),(⟨2,1,1⟩,⟨0,-1,1,0⟩),(⟨5,0,1⟩,⟨4,1,-1,2⟩),(⟨8,-1,0⟩,⟨-6,1,1,2⟩),(⟨7,0,1⟩,⟨10,-1,-1,2⟩),(⟨8,0,2⟩,⟨-4,-1,1,0⟩)]),
  (⟨5,0⟩,[(⟨5,0,0⟩,⟨0,-1,1,0⟩),(⟨5,0,1⟩,⟨0,-1,1,0⟩),(⟨2,1,1⟩,⟨0,-1,1,0⟩),(⟨7,0,1⟩,⟨4,1,-1,2⟩),(⟨8,0,2⟩,⟨-10,1,1,0⟩)]),
  (⟨5,1⟩,[(⟨5,0,1⟩,⟨0,-1,1,0⟩),(⟨7,0,1⟩,⟨0,-1,1,0⟩),(⟨8,0,2⟩,⟨0,-1,1,0⟩)]),
  (⟨7,1⟩,[(⟨7,0,1⟩,⟨0,-1,1,0⟩),(⟨8,0,2⟩,⟨0,-1,1,0⟩)]),
  (⟨8,2⟩,[(⟨8,0,2⟩,⟨0,-1,1,0⟩)])]
theorem cert14 : atlasOK 2 f14 start a14=true := by decide +kernel
theorem val14_3 : total 3 start a14=19116 := by decide +kernel
theorem val14_4 : total 4 start a14=41676 := by decide +kernel
theorem val14_5 : total 5 start a14=77292 := by decide +kernel
theorem val14_6 : total 6 start a14=128940 := by decide +kernel
end Ladder
