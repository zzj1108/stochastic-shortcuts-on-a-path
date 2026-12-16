import Check
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
namespace Ladder
def f01 : Family := [(⟨1,0⟩,⟨7,1⟩)]
def a01 : Atlas := [
  (⟨1,0⟩,[(⟨1,0,0⟩,⟨0,-1,1,0⟩),(⟨4,0,1⟩,⟨0,-1,1,0⟩),(⟨7,0,1⟩,⟨8,-1,-1,2⟩),(⟨8,0,2⟩,⟨-6,-1,1,0⟩)]),
  (⟨4,0⟩,[(⟨3,1,1⟩,⟨0,-1,1,0⟩),(⟨7,0,1⟩,⟨6,1,-1,2⟩),(⟨8,0,2⟩,⟨-8,1,1,0⟩)]),
  (⟨7,1⟩,[(⟨7,0,1⟩,⟨0,-1,1,0⟩),(⟨8,0,2⟩,⟨0,-1,1,0⟩)]),
  (⟨8,2⟩,[(⟨8,0,2⟩,⟨0,-1,1,0⟩)])]
theorem cert01 : atlasOK 2 f01 start a01=true := by decide +kernel
theorem val01_3 : total 3 start a01=22716 := by decide +kernel
theorem val01_4 : total 4 start a01=50220 := by decide +kernel
theorem val01_5 : total 5 start a01=93972 := by decide +kernel
theorem val01_6 : total 6 start a01=157740 := by decide +kernel
end Ladder
