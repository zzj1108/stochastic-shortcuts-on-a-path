import Appendix.RC60Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N60
open Cert
private def cols10_0 : List Nat := columnHints% 60 10 45
private theorem check10_0 : sample.check ((10,45),14042) entries=true := by
  apply check_from_cache sample ((10,45),14042) cols10_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_1 : List Nat := columnHints% 60 10 46
private theorem check10_1 : sample.check ((10,46),14111) entries=true := by
  apply check_from_cache sample ((10,46),14111) cols10_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_2 : List Nat := columnHints% 60 10 47
private theorem check10_2 : sample.check ((10,47),14124) entries=true := by
  apply check_from_cache sample ((10,47),14124) cols10_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_3 : List Nat := columnHints% 60 10 48
private theorem check10_3 : sample.check ((10,48),14121) entries=true := by
  apply check_from_cache sample ((10,48),14121) cols10_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_4 : List Nat := columnHints% 60 10 49
private theorem check10_4 : sample.check ((10,49),14060) entries=true := by
  apply check_from_cache sample ((10,49),14060) cols10_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_5 : List Nat := columnHints% 60 10 50
private theorem check10_5 : sample.check ((10,50),13980) entries=true := by
  apply check_from_cache sample ((10,50),13980) cols10_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_6 : List Nat := columnHints% 60 10 51
private theorem check10_6 : sample.check ((10,51),13840) entries=true := by
  apply check_from_cache sample ((10,51),13840) cols10_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_7 : List Nat := columnHints% 60 10 52
private theorem check10_7 : sample.check ((10,52),13678) entries=true := by
  apply check_from_cache sample ((10,52),13678) cols10_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_8 : List Nat := columnHints% 60 10 53
private theorem check10_8 : sample.check ((10,53),13454) entries=true := by
  apply check_from_cache sample ((10,53),13454) cols10_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_9 : List Nat := columnHints% 60 10 54
private theorem check10_9 : sample.check ((10,54),13205) entries=true := by
  apply check_from_cache sample ((10,54),13205) cols10_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_10 : List Nat := columnHints% 60 10 55
private theorem check10_10 : sample.check ((10,55),12892) entries=true := by
  apply check_from_cache sample ((10,55),12892) cols10_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_11 : List Nat := columnHints% 60 10 56
private theorem check10_11 : sample.check ((10,56),12551) entries=true := by
  apply check_from_cache sample ((10,56),12551) cols10_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block10 : group10.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,45),14042) entries && (sample.check ((10,46),14111) entries && (sample.check ((10,47),14124) entries && (sample.check ((10,48),14121) entries && (sample.check ((10,49),14060) entries && (sample.check ((10,50),13980) entries && (sample.check ((10,51),13840) entries && (sample.check ((10,52),13678) entries && (sample.check ((10,53),13454) entries && (sample.check ((10,54),13205) entries && (sample.check ((10,55),12892) entries && (sample.check ((10,56),12551) entries && (true)))))))))))))=true
  simp only [check10_0,check10_1,check10_2,check10_3,check10_4,check10_5,check10_6,check10_7,check10_8,check10_9,check10_10,check10_11,Bool.true_and]
end Shortcuts.Appendix.N60
