import Check
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
namespace Ladder
def f17 : Family := [(⟨1,1⟩,⟨5,0⟩)]
def a17 : Atlas := [
  (⟨1,1⟩,[(⟨1,0,1⟩,⟨0,-1,1,0⟩),(⟨3,0,1⟩,⟨0,-1,1,0⟩),(⟨5,0,0⟩,⟨6,-1,-1,2⟩),(⟨8,0,2⟩,⟨-4,-1,1,2⟩)]),
  (⟨3,0⟩,[(⟨2,1,0⟩,⟨0,-1,1,0⟩),(⟨5,0,0⟩,⟨4,1,-1,0⟩),(⟨8,0,2⟩,⟨-6,1,1,0⟩)]),
  (⟨5,0⟩,[(⟨5,0,0⟩,⟨0,-1,1,0⟩),(⟨8,0,2⟩,⟨0,-1,1,0⟩)]),
  (⟨8,2⟩,[(⟨8,0,2⟩,⟨0,-1,1,0⟩)])]
theorem cert17 : atlasOK 2 f17 start a17=true := by decide +kernel
theorem val17_3 : total 3 start a17=24420 := by decide +kernel
theorem val17_4 : total 4 start a17=53508 := by decide +kernel
theorem val17_5 : total 5 start a17=99636 := by decide +kernel
theorem val17_6 : total 6 start a17=166740 := by decide +kernel
end Ladder
