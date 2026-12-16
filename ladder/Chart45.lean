import Check
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
namespace Ladder
def f45 : Family := [(⟨38,0⟩,⟨280,1⟩)]
def a45 : Atlas := [
  (⟨38,0⟩,[(⟨38,0,0⟩,⟨0,-1,1,0⟩),(⟨159,0,1⟩,⟨0,-1,1,0⟩),(⟨280,0,1⟩,⟨318,-1,-1,2⟩),(⟨320,0,2⟩,⟨-242,-1,1,0⟩)]),
  (⟨159,0⟩,[(⟨121,1,1⟩,⟨0,-1,1,0⟩),(⟨280,0,1⟩,⟨242,1,-1,2⟩),(⟨320,0,2⟩,⟨-318,1,1,0⟩)]),
  (⟨280,1⟩,[(⟨280,0,1⟩,⟨0,-1,1,0⟩),(⟨320,0,2⟩,⟨0,-1,1,0⟩)]),
  (⟨320,2⟩,[(⟨320,0,2⟩,⟨0,-1,1,0⟩)])]
theorem cert45 : atlasEnd far 2 f45 start a45=true := by decide +kernel
theorem val45_3 : total 3 start a45=1097432796 := by decide +kernel
theorem val45_4 : total 4 start a45=2596290732 := by decide +kernel
theorem val45_5 : total 5 start a45=5064989172 := by decide +kernel
theorem val45_6 : total 6 start a45=8745518316 := by decide +kernel
end Ladder
