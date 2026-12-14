import Check
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
namespace Ladder
def f18 : Family := [(⟨1,1⟩,⟨7,1⟩)]
def a18 : Atlas := [
  (⟨1,1⟩,[(⟨1,0,1⟩,⟨0,-1,1,0⟩),(⟨4,0,2⟩,⟨0,-1,1,0⟩),(⟨7,0,1⟩,⟨8,-1,-1,3⟩),(⟨8,0,2⟩,⟨-6,-1,1,1⟩)]),
  (⟨4,0⟩,[(⟨3,1,1⟩,⟨0,-1,1,0⟩),(⟨7,0,1⟩,⟨6,1,-1,1⟩),(⟨8,0,2⟩,⟨-8,1,1,-1⟩)]),
  (⟨4,1⟩,[(⟨7,0,1⟩,⟨0,-1,1,0⟩),(⟨8,0,2⟩,⟨-8,1,1,-1⟩)]),
  (⟨7,1⟩,[(⟨7,0,1⟩,⟨0,-1,1,0⟩),(⟨8,0,2⟩,⟨0,-1,1,0⟩)]),
  (⟨8,2⟩,[(⟨8,0,2⟩,⟨0,-1,1,0⟩)])]
theorem cert18 : atlasOK 2 f18 start a18=true := by decide +kernel
theorem val18_3 : total 3 start a18=22428 := by decide +kernel
theorem val18_4 : total 4 start a18=49668 := by decide +kernel
theorem val18_5 : total 5 start a18=93072 := by decide +kernel
theorem val18_6 : total 6 start a18=156408 := by decide +kernel
end Ladder
