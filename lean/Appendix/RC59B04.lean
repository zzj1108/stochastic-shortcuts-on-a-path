import Appendix.RC59Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N59
open Cert
private def cols4_0 : List Nat := columnHints% 59 6 46
private theorem check4_0 : sample.check ((6,46),12878) entries=true := by
  apply check_from_cache sample ((6,46),12878) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 59 6 47
private theorem check4_1 : sample.check ((6,47),12860) entries=true := by
  apply check_from_cache sample ((6,47),12860) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 59 6 48
private theorem check4_2 : sample.check ((6,48),12827) entries=true := by
  apply check_from_cache sample ((6,48),12827) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 59 6 49
private theorem check4_3 : sample.check ((6,49),12740) entries=true := by
  apply check_from_cache sample ((6,49),12740) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 59 6 50
private theorem check4_4 : sample.check ((6,50),12635) entries=true := by
  apply check_from_cache sample ((6,50),12635) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 59 6 51
private theorem check4_5 : sample.check ((6,51),12474) entries=true := by
  apply check_from_cache sample ((6,51),12474) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 59 6 52
private theorem check4_6 : sample.check ((6,52),12292) entries=true := by
  apply check_from_cache sample ((6,52),12292) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 59 6 53
private theorem check4_7 : sample.check ((6,53),12052) entries=true := by
  apply check_from_cache sample ((6,53),12052) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 59 6 54
private theorem check4_8 : sample.check ((6,54),11788) entries=true := by
  apply check_from_cache sample ((6,54),11788) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 59 7 37
private theorem check4_9 : sample.check ((7,37),11803) entries=true := by
  apply check_from_cache sample ((7,37),11803) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 59 7 38
private theorem check4_10 : sample.check ((7,38),12040) entries=true := by
  apply check_from_cache sample ((7,38),12040) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 59 7 39
private theorem check4_11 : sample.check ((7,39),12275) entries=true := by
  apply check_from_cache sample ((7,39),12275) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,46),12878) entries && (sample.check ((6,47),12860) entries && (sample.check ((6,48),12827) entries && (sample.check ((6,49),12740) entries && (sample.check ((6,50),12635) entries && (sample.check ((6,51),12474) entries && (sample.check ((6,52),12292) entries && (sample.check ((6,53),12052) entries && (sample.check ((6,54),11788) entries && (sample.check ((7,37),11803) entries && (sample.check ((7,38),12040) entries && (sample.check ((7,39),12275) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N59
