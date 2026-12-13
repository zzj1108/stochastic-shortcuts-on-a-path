import Appendix.RC53Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N53
open Cert
private def cols1_0 : List Nat := columnHints% 53 3 38
private theorem check1_0 : sample.check ((3,38),8568) entries=true := by
  apply check_from_cache sample ((3,38),8568) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 53 3 39
private theorem check1_1 : sample.check ((3,39),8658) entries=true := by
  apply check_from_cache sample ((3,39),8658) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 53 3 40
private theorem check1_2 : sample.check ((3,40),8706) entries=true := by
  apply check_from_cache sample ((3,40),8706) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 53 3 41
private theorem check1_3 : sample.check ((3,41),8745) entries=true := by
  apply check_from_cache sample ((3,41),8745) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 53 3 42
private theorem check1_4 : sample.check ((3,42),8740) entries=true := by
  apply check_from_cache sample ((3,42),8740) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 53 3 43
private theorem check1_5 : sample.check ((3,43),8723) entries=true := by
  apply check_from_cache sample ((3,43),8723) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 53 3 44
private theorem check1_6 : sample.check ((3,44),8660) entries=true := by
  apply check_from_cache sample ((3,44),8660) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 53 3 45
private theorem check1_7 : sample.check ((3,45),8582) entries=true := by
  apply check_from_cache sample ((3,45),8582) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 53 3 46
private theorem check1_8 : sample.check ((3,46),8456) entries=true := by
  apply check_from_cache sample ((3,46),8456) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 53 3 47
private theorem check1_9 : sample.check ((3,47),8312) entries=true := by
  apply check_from_cache sample ((3,47),8312) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 53 4 34
private theorem check1_10 : sample.check ((4,34),8278) entries=true := by
  apply check_from_cache sample ((4,34),8278) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 53 4 35
private theorem check1_11 : sample.check ((4,35),8440) entries=true := by
  apply check_from_cache sample ((4,35),8440) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,38),8568) entries && (sample.check ((3,39),8658) entries && (sample.check ((3,40),8706) entries && (sample.check ((3,41),8745) entries && (sample.check ((3,42),8740) entries && (sample.check ((3,43),8723) entries && (sample.check ((3,44),8660) entries && (sample.check ((3,45),8582) entries && (sample.check ((3,46),8456) entries && (sample.check ((3,47),8312) entries && (sample.check ((4,34),8278) entries && (sample.check ((4,35),8440) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N53
