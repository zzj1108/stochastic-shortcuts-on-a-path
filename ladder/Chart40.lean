import Check
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
namespace Ladder
def f40 : Family := [(⟨122,0⟩,⟨280,1⟩)]
def a40 : Atlas := [
  (⟨122,0⟩,[(⟨122,0,0⟩,⟨0,-1,1,0⟩),(⟨201,0,1⟩,⟨0,-1,1,0⟩),(⟨280,0,1⟩,⟨402,-1,-1,2⟩),(⟨320,0,2⟩,⟨-158,-1,1,0⟩)]),
  (⟨201,0⟩,[(⟨79,1,1⟩,⟨0,-1,1,0⟩),(⟨280,0,1⟩,⟨158,1,-1,2⟩),(⟨320,0,2⟩,⟨-402,1,1,0⟩)]),
  (⟨280,1⟩,[(⟨280,0,1⟩,⟨0,-1,1,0⟩),(⟨320,0,2⟩,⟨0,-1,1,0⟩)]),
  (⟨320,2⟩,[(⟨320,0,2⟩,⟨0,-1,1,0⟩)])]
theorem cert40 : atlasEnd far 2 f40 start a40=true := by decide +kernel
theorem val40_3 : total 3 start a40=1147851444 := by decide +kernel
theorem val40_4 : total 4 start a40=2715477996 := by decide +kernel
theorem val40_5 : total 5 start a40=5297397852 := by decide +kernel
theorem val40_6 : total 6 start a40=9146684172 := by decide +kernel
end Ladder
