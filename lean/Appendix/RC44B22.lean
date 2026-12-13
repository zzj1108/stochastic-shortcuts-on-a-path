import Appendix.RC44Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N44
open Cert
private def cols22_0 : List Nat := columnHints% 44 14 39
private theorem check22_0 : sample.check ((14,39),4880) entries=true := by
  apply check_from_cache sample ((14,39),4880) cols22_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_1 : List Nat := columnHints% 44 14 40
private theorem check22_1 : sample.check ((14,40),4742) entries=true := by
  apply check_from_cache sample ((14,40),4742) cols22_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check22_2 : sample.check ((14,41),4550) entries=true := by decide +kernel
private theorem check22_3 : sample.check ((14,42),4333) entries=true := by decide +kernel
private theorem check22_4 : sample.check ((15,29),4291) entries=true := by decide +kernel
private theorem check22_5 : sample.check ((15,30),4466) entries=true := by decide +kernel
private def cols22_6 : List Nat := columnHints% 44 15 31
private theorem check22_6 : sample.check ((15,31),4632) entries=true := by
  apply check_from_cache sample ((15,31),4632) cols22_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_7 : List Nat := columnHints% 44 15 32
private theorem check22_7 : sample.check ((15,32),4752) entries=true := by
  apply check_from_cache sample ((15,32),4752) cols22_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_8 : List Nat := columnHints% 44 15 33
private theorem check22_8 : sample.check ((15,33),4860) entries=true := by
  apply check_from_cache sample ((15,33),4860) cols22_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_9 : List Nat := columnHints% 44 15 34
private theorem check22_9 : sample.check ((15,34),4920) entries=true := by
  apply check_from_cache sample ((15,34),4920) cols22_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_10 : List Nat := columnHints% 44 15 35
private theorem check22_10 : sample.check ((15,35),4965) entries=true := by
  apply check_from_cache sample ((15,35),4965) cols22_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_11 : List Nat := columnHints% 44 15 36
private theorem check22_11 : sample.check ((15,36),4960) entries=true := by
  apply check_from_cache sample ((15,36),4960) cols22_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block22 : group22.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((14,39),4880) entries && (sample.check ((14,40),4742) entries && (sample.check ((14,41),4550) entries && (sample.check ((14,42),4333) entries && (sample.check ((15,29),4291) entries && (sample.check ((15,30),4466) entries && (sample.check ((15,31),4632) entries && (sample.check ((15,32),4752) entries && (sample.check ((15,33),4860) entries && (sample.check ((15,34),4920) entries && (sample.check ((15,35),4965) entries && (sample.check ((15,36),4960) entries && (true)))))))))))))=true
  simp only [check22_0,check22_1,check22_2,check22_3,check22_4,check22_5,check22_6,check22_7,check22_8,check22_9,check22_10,check22_11,Bool.true_and]
end Shortcuts.Appendix.N44
