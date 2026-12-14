import Check
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
namespace Ladder
def f27 : Family := [(⟨40,0⟩,⟨200,0⟩)]
def a27 : Atlas := [
  (⟨40,0⟩,[(⟨40,0,0⟩,⟨0,-1,1,0⟩),(⟨120,0,1⟩,⟨0,-1,1,0⟩),(⟨200,0,0⟩,⟨240,-1,-1,1⟩),(⟨320,0,2⟩,⟨-160,-1,1,1⟩)]),
  (⟨120,-1⟩,[(⟨80,1,1⟩,⟨0,-1,1,0⟩),(⟨200,0,0⟩,⟨160,1,-1,1⟩),(⟨320,0,2⟩,⟨-240,1,1,1⟩)]),
  (⟨120,0⟩,[(⟨200,0,0⟩,⟨0,-1,1,0⟩),(⟨320,0,2⟩,⟨-240,1,1,1⟩)]),
  (⟨200,0⟩,[(⟨200,0,0⟩,⟨0,-1,1,0⟩),(⟨320,0,2⟩,⟨0,-1,1,0⟩)]),
  (⟨320,2⟩,[(⟨320,0,2⟩,⟨0,-1,1,0⟩)])]
theorem cert27 : atlasEnd far 2 f27 start a27=true := by decide +kernel
theorem val27_3 : total 3 start a27=1143439692 := by decide +kernel
theorem val27_4 : total 4 start a27=2704515852 := by decide +kernel
theorem val27_5 : total 5 start a27=5275396812 := by decide +kernel
theorem val27_6 : total 6 start a27=9107986572 := by decide +kernel
end Ladder
