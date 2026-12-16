import Check
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
namespace Ladder
def f11 : Family := [(⟨1,-1⟩,⟨5,0⟩)]
def a11 : Atlas := [
  (⟨1,-1⟩,[(⟨1,0,-1⟩,⟨0,-1,1,0⟩),(⟨3,0,0⟩,⟨0,-1,1,0⟩),(⟨5,0,0⟩,⟨6,-1,-1,0⟩),(⟨8,0,2⟩,⟨-4,-1,1,0⟩)]),
  (⟨3,-1⟩,[(⟨2,1,1⟩,⟨0,-1,1,0⟩),(⟨5,0,0⟩,⟨4,1,-1,2⟩),(⟨8,0,2⟩,⟨-6,1,1,2⟩)]),
  (⟨5,0⟩,[(⟨5,0,0⟩,⟨0,-1,1,0⟩),(⟨8,0,2⟩,⟨0,-1,1,0⟩)]),
  (⟨8,2⟩,[(⟨8,0,2⟩,⟨0,-1,1,0⟩)])]
theorem cert11 : atlasOK 2 f11 start a11=true := by decide +kernel
theorem val11_3 : total 3 start a11=24828 := by decide +kernel
theorem val11_4 : total 4 start a11=54348 := by decide +kernel
theorem val11_5 : total 5 start a11=101052 := by decide +kernel
theorem val11_6 : total 6 start a11=168876 := by decide +kernel
end Ladder
