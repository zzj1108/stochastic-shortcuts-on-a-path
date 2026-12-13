import Appendix.RC44Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N44
open Cert
private def cols23_0 : List Nat := columnHints% 44 15 37
private theorem check23_0 : sample.check ((15,37),4937) entries=true := by
  apply check_from_cache sample ((15,37),4937) cols23_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols23_1 : List Nat := columnHints% 44 15 38
private theorem check23_1 : sample.check ((15,38),4862) entries=true := by
  apply check_from_cache sample ((15,38),4862) cols23_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check23_2 : sample.check ((15,39),4766) entries=true := by decide +kernel
private theorem check23_3 : sample.check ((15,40),4616) entries=true := by decide +kernel
private theorem check23_4 : sample.check ((15,41),4442) entries=true := by decide +kernel
private theorem check23_5 : sample.check ((15,42),4212) entries=true := by decide +kernel
private theorem check23_6 : sample.check ((16,30),4265) entries=true := by decide +kernel
private theorem check23_7 : sample.check ((16,31),4424) entries=true := by decide +kernel
private theorem check23_8 : sample.check ((16,32),4572) entries=true := by decide +kernel
private theorem check23_9 : sample.check ((16,33),4672) entries=true := by decide +kernel
private theorem check23_10 : sample.check ((16,34),4758) entries=true := by decide +kernel
private def cols23_11 : List Nat := columnHints% 44 16 35
private theorem check23_11 : sample.check ((16,35),4794) entries=true := by
  apply check_from_cache sample ((16,35),4794) cols23_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block23 : group23.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((15,37),4937) entries && (sample.check ((15,38),4862) entries && (sample.check ((15,39),4766) entries && (sample.check ((15,40),4616) entries && (sample.check ((15,41),4442) entries && (sample.check ((15,42),4212) entries && (sample.check ((16,30),4265) entries && (sample.check ((16,31),4424) entries && (sample.check ((16,32),4572) entries && (sample.check ((16,33),4672) entries && (sample.check ((16,34),4758) entries && (sample.check ((16,35),4794) entries && (true)))))))))))))=true
  simp only [check23_0,check23_1,check23_2,check23_3,check23_4,check23_5,check23_6,check23_7,check23_8,check23_9,check23_10,check23_11,Bool.true_and]
end Shortcuts.Appendix.N44
