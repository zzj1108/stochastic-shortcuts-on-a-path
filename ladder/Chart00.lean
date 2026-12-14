import Check
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
namespace Ladder
def f00 : Family := [(⟨1,0⟩,⟨5,0⟩)]
def a00 : Atlas := [
  (⟨1,0⟩,[(⟨1,0,0⟩,⟨0,-1,1,0⟩),(⟨3,0,1⟩,⟨0,-1,1,0⟩),(⟨5,0,0⟩,⟨6,-1,-1,1⟩),(⟨8,0,2⟩,⟨-4,-1,1,1⟩)]),
  (⟨3,-1⟩,[(⟨2,1,1⟩,⟨0,-1,1,0⟩),(⟨5,0,0⟩,⟨4,1,-1,1⟩),(⟨8,0,2⟩,⟨-6,1,1,1⟩)]),
  (⟨3,0⟩,[(⟨5,0,0⟩,⟨0,-1,1,0⟩),(⟨8,0,2⟩,⟨-6,1,1,1⟩)]),
  (⟨5,0⟩,[(⟨5,0,0⟩,⟨0,-1,1,0⟩),(⟨8,0,2⟩,⟨0,-1,1,0⟩)]),
  (⟨8,2⟩,[(⟨8,0,2⟩,⟨0,-1,1,0⟩)])]
theorem cert00 : atlasOK 2 f00 start a00=true := by decide +kernel
theorem val00_3 : total 3 start a00=24432 := by decide +kernel
theorem val00_4 : total 4 start a00=53676 := by decide +kernel
theorem val00_5 : total 5 start a00=100032 := by decide +kernel
theorem val00_6 : total 6 start a00=167436 := by decide +kernel
end Ladder
