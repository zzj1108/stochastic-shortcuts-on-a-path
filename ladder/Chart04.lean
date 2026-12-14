import Check
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
namespace Ladder
def f04 : Family := [(⟨1,0⟩,⟨5,0⟩),(⟨3,0⟩,⟨7,1⟩)]
def a04 : Atlas := [
  (⟨1,0⟩,[(⟨1,0,0⟩,⟨0,-1,1,0⟩),(⟨3,0,0⟩,⟨0,-1,1,0⟩),(⟨3,0,1⟩,⟨0,-1,1,0⟩),(⟨5,0,1⟩,⟨6,-1,-1,1⟩),(⟨7,0,1⟩,⟨-4,-1,1,1⟩),(⟨8,0,2⟩,⟨-4,-1,1,0⟩)]),
  (⟨3,0⟩,[(⟨3,0,0⟩,⟨0,-1,1,0⟩),(⟨2,1,1⟩,⟨0,-1,1,0⟩),(⟨5,0,1⟩,⟨4,1,-1,1⟩),(⟨8,-1,1⟩,⟨-6,1,1,1⟩),(⟨7,0,1⟩,⟨10,-1,-1,2⟩),(⟨8,0,2⟩,⟨-4,-1,1,0⟩)]),
  (⟨5,0⟩,[(⟨5,0,0⟩,⟨0,-1,1,0⟩),(⟨5,0,1⟩,⟨0,-1,1,0⟩),(⟨2,1,1⟩,⟨0,-1,1,0⟩),(⟨7,0,1⟩,⟨4,1,-1,2⟩),(⟨8,0,2⟩,⟨-10,1,1,0⟩)]),
  (⟨5,1⟩,[(⟨5,0,1⟩,⟨0,-1,1,0⟩),(⟨7,0,1⟩,⟨0,-1,1,0⟩),(⟨8,0,2⟩,⟨0,-1,1,0⟩)]),
  (⟨7,1⟩,[(⟨7,0,1⟩,⟨0,-1,1,0⟩),(⟨8,0,2⟩,⟨0,-1,1,0⟩)]),
  (⟨8,2⟩,[(⟨8,0,2⟩,⟨0,-1,1,0⟩)])]
theorem cert04 : atlasOK 2 f04 start a04=true := by decide +kernel
theorem val04_3 : total 3 start a04=19044 := by decide +kernel
theorem val04_4 : total 4 start a04=41580 := by decide +kernel
theorem val04_5 : total 5 start a04=77172 := by decide +kernel
theorem val04_6 : total 6 start a04=128796 := by decide +kernel
end Ladder
