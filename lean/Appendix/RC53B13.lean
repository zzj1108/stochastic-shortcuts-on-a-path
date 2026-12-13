import Appendix.RC53Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N53
open Cert
private def cols13_0 : List Nat := columnHints% 53 11 39
private theorem check13_0 : sample.check ((11,39),9580) entries=true := by
  apply check_from_cache sample ((11,39),9580) cols13_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_1 : List Nat := columnHints% 53 11 40
private theorem check13_1 : sample.check ((11,40),9646) entries=true := by
  apply check_from_cache sample ((11,40),9646) cols13_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_2 : List Nat := columnHints% 53 11 41
private theorem check13_2 : sample.check ((11,41),9699) entries=true := by
  apply check_from_cache sample ((11,41),9699) cols13_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_3 : List Nat := columnHints% 53 11 42
private theorem check13_3 : sample.check ((11,42),9700) entries=true := by
  apply check_from_cache sample ((11,42),9700) cols13_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_4 : List Nat := columnHints% 53 11 43
private theorem check13_4 : sample.check ((11,43),9685) entries=true := by
  apply check_from_cache sample ((11,43),9685) cols13_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_5 : List Nat := columnHints% 53 11 44
private theorem check13_5 : sample.check ((11,44),9616) entries=true := by
  apply check_from_cache sample ((11,44),9616) cols13_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_6 : List Nat := columnHints% 53 11 45
private theorem check13_6 : sample.check ((11,45),9528) entries=true := by
  apply check_from_cache sample ((11,45),9528) cols13_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_7 : List Nat := columnHints% 53 11 46
private theorem check13_7 : sample.check ((11,46),9384) entries=true := by
  apply check_from_cache sample ((11,46),9384) cols13_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_8 : List Nat := columnHints% 53 11 47
private theorem check13_8 : sample.check ((11,47),9218) entries=true := by
  apply check_from_cache sample ((11,47),9218) cols13_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_9 : List Nat := columnHints% 53 11 48
private theorem check13_9 : sample.check ((11,48),8994) entries=true := by
  apply check_from_cache sample ((11,48),8994) cols13_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_10 : List Nat := columnHints% 53 11 49
private theorem check13_10 : sample.check ((11,49),8745) entries=true := by
  apply check_from_cache sample ((11,49),8745) cols13_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_11 : List Nat := columnHints% 53 11 50
private theorem check13_11 : sample.check ((11,50),8436) entries=true := by
  apply check_from_cache sample ((11,50),8436) cols13_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block13 : group13.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,39),9580) entries && (sample.check ((11,40),9646) entries && (sample.check ((11,41),9699) entries && (sample.check ((11,42),9700) entries && (sample.check ((11,43),9685) entries && (sample.check ((11,44),9616) entries && (sample.check ((11,45),9528) entries && (sample.check ((11,46),9384) entries && (sample.check ((11,47),9218) entries && (sample.check ((11,48),8994) entries && (sample.check ((11,49),8745) entries && (sample.check ((11,50),8436) entries && (true)))))))))))))=true
  simp only [check13_0,check13_1,check13_2,check13_3,check13_4,check13_5,check13_6,check13_7,check13_8,check13_9,check13_10,check13_11,Bool.true_and]
end Shortcuts.Appendix.N53
