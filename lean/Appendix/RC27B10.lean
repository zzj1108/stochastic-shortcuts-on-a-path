import Appendix.RC27Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N27
open Cert
private def cols10_0 : List Nat := columnHints% 27 9 18
private theorem check10_0 : sample.check ((9,18),956) entries=true := by
  apply check_from_cache sample ((9,18),956) cols10_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_1 : List Nat := columnHints% 27 9 19
private theorem check10_1 : sample.check ((9,19),1022) entries=true := by
  apply check_from_cache sample ((9,19),1022) cols10_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_2 : List Nat := columnHints% 27 9 20
private theorem check10_2 : sample.check ((9,20),1060) entries=true := by
  apply check_from_cache sample ((9,20),1060) cols10_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_3 : List Nat := columnHints% 27 9 21
private theorem check10_3 : sample.check ((9,21),1090) entries=true := by
  apply check_from_cache sample ((9,21),1090) cols10_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_4 : List Nat := columnHints% 27 9 22
private theorem check10_4 : sample.check ((9,22),1090) entries=true := by
  apply check_from_cache sample ((9,22),1090) cols10_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_5 : List Nat := columnHints% 27 9 23
private theorem check10_5 : sample.check ((9,23),1079) entries=true := by
  apply check_from_cache sample ((9,23),1079) cols10_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_6 : List Nat := columnHints% 27 9 24
private theorem check10_6 : sample.check ((9,24),1036) entries=true := by
  apply check_from_cache sample ((9,24),1036) cols10_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_7 : List Nat := columnHints% 27 9 25
private theorem check10_7 : sample.check ((9,25),979) entries=true := by
  apply check_from_cache sample ((9,25),979) cols10_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check10_8 : sample.check ((9,26),888) entries=true := by decide +kernel
private theorem check10_9 : sample.check ((10,17),788) entries=true := by decide +kernel
private theorem check10_10 : sample.check ((10,18),878) entries=true := by decide +kernel
private theorem check10_11 : sample.check ((10,19),940) entries=true := by decide +kernel
theorem block10 : group10.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,18),956) entries && (sample.check ((9,19),1022) entries && (sample.check ((9,20),1060) entries && (sample.check ((9,21),1090) entries && (sample.check ((9,22),1090) entries && (sample.check ((9,23),1079) entries && (sample.check ((9,24),1036) entries && (sample.check ((9,25),979) entries && (sample.check ((9,26),888) entries && (sample.check ((10,17),788) entries && (sample.check ((10,18),878) entries && (sample.check ((10,19),940) entries && (true)))))))))))))=true
  simp only [check10_0,check10_1,check10_2,check10_3,check10_4,check10_5,check10_6,check10_7,check10_8,check10_9,check10_10,check10_11,Bool.true_and]
end Shortcuts.Appendix.N27
