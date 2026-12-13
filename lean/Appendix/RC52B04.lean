import Appendix.RC52Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N52
open Cert
private def cols4_0 : List Nat := columnHints% 52 9 45
private theorem check4_0 : sample.check ((9,45),8859) entries=true := by
  apply check_from_cache sample ((9,45),8859) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check4_1 : sample.check ((9,46),8688) entries=true := by decide +kernel
private theorem check4_2 : sample.check ((10,35),8624) entries=true := by decide +kernel
private def cols4_3 : List Nat := columnHints% 52 10 36
private theorem check4_3 : sample.check ((10,36),8794) entries=true := by
  apply check_from_cache sample ((10,36),8794) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 52 10 37
private theorem check4_4 : sample.check ((10,37),8918) entries=true := by
  apply check_from_cache sample ((10,37),8918) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 52 10 38
private theorem check4_5 : sample.check ((10,38),9033) entries=true := by
  apply check_from_cache sample ((10,38),9033) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 52 10 39
private theorem check4_6 : sample.check ((10,39),9100) entries=true := by
  apply check_from_cache sample ((10,39),9100) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 52 10 40
private theorem check4_7 : sample.check ((10,40),9155) entries=true := by
  apply check_from_cache sample ((10,40),9155) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 52 10 41
private theorem check4_8 : sample.check ((10,41),9160) entries=true := by
  apply check_from_cache sample ((10,41),9160) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 52 10 42
private theorem check4_9 : sample.check ((10,42),9150) entries=true := by
  apply check_from_cache sample ((10,42),9150) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 52 10 43
private theorem check4_10 : sample.check ((10,43),9088) entries=true := by
  apply check_from_cache sample ((10,43),9088) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 52 10 44
private theorem check4_11 : sample.check ((10,44),9008) entries=true := by
  apply check_from_cache sample ((10,44),9008) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,45),8859) entries && (sample.check ((9,46),8688) entries && (sample.check ((10,35),8624) entries && (sample.check ((10,36),8794) entries && (sample.check ((10,37),8918) entries && (sample.check ((10,38),9033) entries && (sample.check ((10,39),9100) entries && (sample.check ((10,40),9155) entries && (sample.check ((10,41),9160) entries && (sample.check ((10,42),9150) entries && (sample.check ((10,43),9088) entries && (sample.check ((10,44),9008) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N52
