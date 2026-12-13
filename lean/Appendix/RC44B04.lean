import Appendix.RC44Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N44
open Cert
private def cols4_0 : List Nat := columnHints% 44 3 31
private theorem check4_0 : sample.check ((3,31),4927) entries=true := by
  apply check_from_cache sample ((3,31),4927) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 44 3 32
private theorem check4_1 : sample.check ((3,32),4984) entries=true := by
  apply check_from_cache sample ((3,32),4984) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 44 3 33
private theorem check4_2 : sample.check ((3,33),5035) entries=true := by
  apply check_from_cache sample ((3,33),5035) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 44 3 34
private theorem check4_3 : sample.check ((3,34),5050) entries=true := by
  apply check_from_cache sample ((3,34),5050) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 44 3 35
private theorem check4_4 : sample.check ((3,35),5056) entries=true := by
  apply check_from_cache sample ((3,35),5056) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 44 3 36
private theorem check4_5 : sample.check ((3,36),5024) entries=true := by
  apply check_from_cache sample ((3,36),5024) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 44 3 37
private theorem check4_6 : sample.check ((3,37),4980) entries=true := by
  apply check_from_cache sample ((3,37),4980) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 44 3 38
private theorem check4_7 : sample.check ((3,38),4896) entries=true := by
  apply check_from_cache sample ((3,38),4896) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 44 3 39
private theorem check4_8 : sample.check ((3,39),4797) entries=true := by
  apply check_from_cache sample ((3,39),4797) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 44 3 40
private theorem check4_9 : sample.check ((3,40),4656) entries=true := by
  apply check_from_cache sample ((3,40),4656) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 44 3 41
private theorem check4_10 : sample.check ((3,41),4497) entries=true := by
  apply check_from_cache sample ((3,41),4497) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 44 3 42
private theorem check4_11 : sample.check ((3,42),4294) entries=true := by
  apply check_from_cache sample ((3,42),4294) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,31),4927) entries && (sample.check ((3,32),4984) entries && (sample.check ((3,33),5035) entries && (sample.check ((3,34),5050) entries && (sample.check ((3,35),5056) entries && (sample.check ((3,36),5024) entries && (sample.check ((3,37),4980) entries && (sample.check ((3,38),4896) entries && (sample.check ((3,39),4797) entries && (sample.check ((3,40),4656) entries && (sample.check ((3,41),4497) entries && (sample.check ((3,42),4294) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N44
