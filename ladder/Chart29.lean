import Check
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
namespace Ladder
def f29 : Family := [(⟨120,0⟩,⟨280,1⟩)]
def a29 : Atlas := [
  (⟨120,0⟩,[(⟨120,0,0⟩,⟨0,-1,1,0⟩),(⟨200,0,1⟩,⟨0,-1,1,0⟩),(⟨280,0,1⟩,⟨400,-1,-1,2⟩),(⟨320,0,2⟩,⟨-160,-1,1,0⟩)]),
  (⟨200,0⟩,[(⟨80,1,1⟩,⟨0,-1,1,0⟩),(⟨280,0,1⟩,⟨160,1,-1,2⟩),(⟨320,0,2⟩,⟨-400,1,1,0⟩)]),
  (⟨280,1⟩,[(⟨280,0,1⟩,⟨0,-1,1,0⟩),(⟨320,0,2⟩,⟨0,-1,1,0⟩)]),
  (⟨320,2⟩,[(⟨320,0,2⟩,⟨0,-1,1,0⟩)])]
theorem cert29 : atlasEnd far 2 f29 start a29=true := by decide +kernel
theorem val29_3 : total 3 start a29=1142572812 := by decide +kernel
theorem val29_4 : total 4 start a29=2702976012 := by decide +kernel
theorem val29_5 : total 5 start a29=5272992012 := by decide +kernel
theorem val29_6 : total 6 start a29=9104524812 := by decide +kernel
end Ladder
