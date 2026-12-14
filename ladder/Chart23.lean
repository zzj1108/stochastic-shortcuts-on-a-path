import Check
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
namespace Ladder
def f23 : Family := [(⟨3,2⟩,⟨7,1⟩)]
def a23 : Atlas := [
  (⟨3,2⟩,[(⟨3,0,2⟩,⟨0,-1,1,0⟩),(⟨5,0,2⟩,⟨0,-1,1,0⟩),(⟨7,0,1⟩,⟨10,-1,-1,4⟩),(⟨8,0,2⟩,⟨-4,-1,1,2⟩)]),
  (⟨5,1⟩,[(⟨2,1,0⟩,⟨0,-1,1,0⟩),(⟨7,0,1⟩,⟨4,1,-1,0⟩),(⟨8,0,2⟩,⟨-10,1,1,-2⟩)]),
  (⟨7,1⟩,[(⟨7,0,1⟩,⟨0,-1,1,0⟩),(⟨8,0,2⟩,⟨0,-1,1,0⟩)]),
  (⟨8,2⟩,[(⟨8,0,2⟩,⟨0,-1,1,0⟩)])]
theorem cert23 : atlasOK 2 f23 start a23=true := by decide +kernel
theorem val23_3 : total 3 start a23=25260 := by decide +kernel
theorem val23_4 : total 4 start a23=55020 := by decide +kernel
theorem val23_5 : total 5 start a23=102012 := by decide +kernel
theorem val23_6 : total 6 start a23=170172 := by decide +kernel
end Ladder
