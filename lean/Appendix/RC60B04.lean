import Appendix.RC60Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N60
open Cert
private def cols4_0 : List Nat := columnHints% 60 6 50
private theorem check4_0 : sample.check ((6,50),13377) entries=true := by
  apply check_from_cache sample ((6,50),13377) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 60 6 51
private theorem check4_1 : sample.check ((6,51),13244) entries=true := by
  apply check_from_cache sample ((6,51),13244) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 60 6 52
private theorem check4_2 : sample.check ((6,52),13091) entries=true := by
  apply check_from_cache sample ((6,52),13091) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 60 6 53
private theorem check4_3 : sample.check ((6,53),12880) entries=true := by
  apply check_from_cache sample ((6,53),12880) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 60 6 54
private theorem check4_4 : sample.check ((6,54),12646) entries=true := by
  apply check_from_cache sample ((6,54),12646) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 60 6 55
private theorem check4_5 : sample.check ((6,55),12352) entries=true := by
  apply check_from_cache sample ((6,55),12352) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 60 7 38
private theorem check4_6 : sample.check ((7,38),12490) entries=true := by
  apply check_from_cache sample ((7,38),12490) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 60 7 39
private theorem check4_7 : sample.check ((7,39),12748) entries=true := by
  apply check_from_cache sample ((7,39),12748) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 60 7 40
private theorem check4_8 : sample.check ((7,40),12960) entries=true := by
  apply check_from_cache sample ((7,40),12960) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 60 7 41
private theorem check4_9 : sample.check ((7,41),13168) entries=true := by
  apply check_from_cache sample ((7,41),13168) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 60 7 42
private theorem check4_10 : sample.check ((7,42),13328) entries=true := by
  apply check_from_cache sample ((7,42),13328) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 60 7 43
private theorem check4_11 : sample.check ((7,43),13481) entries=true := by
  apply check_from_cache sample ((7,43),13481) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,50),13377) entries && (sample.check ((6,51),13244) entries && (sample.check ((6,52),13091) entries && (sample.check ((6,53),12880) entries && (sample.check ((6,54),12646) entries && (sample.check ((6,55),12352) entries && (sample.check ((7,38),12490) entries && (sample.check ((7,39),12748) entries && (sample.check ((7,40),12960) entries && (sample.check ((7,41),13168) entries && (sample.check ((7,42),13328) entries && (sample.check ((7,43),13481) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N60
