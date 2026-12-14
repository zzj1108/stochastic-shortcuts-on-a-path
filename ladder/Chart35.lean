import Check
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
namespace Ladder
def f35 : Family := [(⟨42,0⟩,⟨280,1⟩)]
def a35 : Atlas := [
  (⟨42,0⟩,[(⟨42,0,0⟩,⟨0,-1,1,0⟩),(⟨161,0,1⟩,⟨0,-1,1,0⟩),(⟨280,0,1⟩,⟨322,-1,-1,2⟩),(⟨320,0,2⟩,⟨-238,-1,1,0⟩)]),
  (⟨161,0⟩,[(⟨119,1,1⟩,⟨0,-1,1,0⟩),(⟨280,0,1⟩,⟨238,1,-1,2⟩),(⟨320,0,2⟩,⟨-322,1,1,0⟩)]),
  (⟨280,1⟩,[(⟨280,0,1⟩,⟨0,-1,1,0⟩),(⟨320,0,2⟩,⟨0,-1,1,0⟩)]),
  (⟨320,2⟩,[(⟨320,0,2⟩,⟨0,-1,1,0⟩)])]
theorem cert35 : atlasEnd far 2 f35 start a35=true := by decide +kernel
theorem val35_3 : total 3 start a35=1090191444 := by decide +kernel
theorem val35_4 : total 4 start a35=2579115756 := by decide +kernel
theorem val35_5 : total 5 start a35=5031432252 := by decide +kernel
theorem val35_6 : total 6 start a35=8687518092 := by decide +kernel
end Ladder
