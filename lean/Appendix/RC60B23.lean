import Appendix.RC60Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N60
open Cert
private theorem check23_0 : sample.check ((18,55),12396) entries=true := by decide +kernel
private theorem check23_1 : sample.check ((19,42),12430) entries=true := by decide +kernel
private theorem check23_2 : sample.check ((19,43),12682) entries=true := by decide +kernel
private theorem check23_3 : sample.check ((19,44),12872) entries=true := by decide +kernel
private theorem check23_4 : sample.check ((19,45),13046) entries=true := by decide +kernel
private theorem check23_5 : sample.check ((19,46),13156) entries=true := by decide +kernel
private def cols23_6 : List Nat := columnHints% 60 19 47
private theorem check23_6 : sample.check ((19,47),13247) entries=true := by
  apply check_from_cache sample ((19,47),13247) cols23_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols23_7 : List Nat := columnHints% 60 19 48
private theorem check23_7 : sample.check ((19,48),13272) entries=true := by
  apply check_from_cache sample ((19,48),13272) cols23_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check23_8 : sample.check ((19,49),13275) entries=true := by decide +kernel
private theorem check23_9 : sample.check ((19,50),13210) entries=true := by decide +kernel
private theorem check23_10 : sample.check ((19,51),13120) entries=true := by decide +kernel
private theorem check23_11 : sample.check ((19,52),12960) entries=true := by decide +kernel
theorem block23 : group23.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((18,55),12396) entries && (sample.check ((19,42),12430) entries && (sample.check ((19,43),12682) entries && (sample.check ((19,44),12872) entries && (sample.check ((19,45),13046) entries && (sample.check ((19,46),13156) entries && (sample.check ((19,47),13247) entries && (sample.check ((19,48),13272) entries && (sample.check ((19,49),13275) entries && (sample.check ((19,50),13210) entries && (sample.check ((19,51),13120) entries && (sample.check ((19,52),12960) entries && (true)))))))))))))=true
  simp only [check23_0,check23_1,check23_2,check23_3,check23_4,check23_5,check23_6,check23_7,check23_8,check23_9,check23_10,check23_11,Bool.true_and]
end Shortcuts.Appendix.N60
