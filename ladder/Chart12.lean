import Check
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
namespace Ladder
def f12 : Family := [(⟨1,-1⟩,⟨7,1⟩)]
def a12 : Atlas := [
  (⟨1,-1⟩,[(⟨1,0,-1⟩,⟨0,-1,1,0⟩),(⟨4,0,1⟩,⟨0,-1,1,0⟩),(⟨7,0,1⟩,⟨8,-1,-1,1⟩),(⟨8,0,2⟩,⟨-6,-1,1,-1⟩)]),
  (⟨4,-1⟩,[(⟨3,1,2⟩,⟨0,-1,1,0⟩),(⟨7,0,1⟩,⟨6,1,-1,3⟩),(⟨8,0,2⟩,⟨-8,1,1,1⟩)]),
  (⟨4,0⟩,[(⟨7,0,1⟩,⟨0,-1,1,0⟩),(⟨8,0,2⟩,⟨-8,1,1,1⟩)]),
  (⟨7,1⟩,[(⟨7,0,1⟩,⟨0,-1,1,0⟩),(⟨8,0,2⟩,⟨0,-1,1,0⟩)]),
  (⟨8,2⟩,[(⟨8,0,2⟩,⟨0,-1,1,0⟩)])]
theorem cert12 : atlasOK 2 f12 start a12=true := by decide +kernel
theorem val12_3 : total 3 start a12=23112 := by decide +kernel
theorem val12_4 : total 4 start a12=50916 := by decide +kernel
theorem val12_5 : total 5 start a12=95052 := by decide +kernel
theorem val12_6 : total 6 start a12=159288 := by decide +kernel
end Ladder
