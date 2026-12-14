import Check
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
namespace Ladder
def f07 : Family := [(⟨3,1⟩,⟨7,1⟩)]
def a07 : Atlas := [
  (⟨3,1⟩,[(⟨3,0,1⟩,⟨0,-1,1,0⟩),(⟨5,0,2⟩,⟨0,-1,1,0⟩),(⟨7,0,1⟩,⟨10,-1,-1,3⟩),(⟨8,0,2⟩,⟨-4,-1,1,1⟩)]),
  (⟨5,0⟩,[(⟨2,1,1⟩,⟨0,-1,1,0⟩),(⟨7,0,1⟩,⟨4,1,-1,1⟩),(⟨8,0,2⟩,⟨-10,1,1,-1⟩)]),
  (⟨5,1⟩,[(⟨7,0,1⟩,⟨0,-1,1,0⟩),(⟨8,0,2⟩,⟨-10,1,1,-1⟩)]),
  (⟨7,1⟩,[(⟨7,0,1⟩,⟨0,-1,1,0⟩),(⟨8,0,2⟩,⟨0,-1,1,0⟩)]),
  (⟨8,2⟩,[(⟨8,0,2⟩,⟨0,-1,1,0⟩)])]
theorem cert07 : atlasOK 2 f07 start a07=true := by decide +kernel
theorem val07_3 : total 3 start a07=24432 := by decide +kernel
theorem val07_4 : total 4 start a07=53676 := by decide +kernel
theorem val07_5 : total 5 start a07=100032 := by decide +kernel
theorem val07_6 : total 6 start a07=167436 := by decide +kernel
end Ladder
