import Appendix.RC49Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N49
open Cert
private def cols4_0 : List Nat := columnHints% 49 5 33
private theorem check4_0 : sample.check ((5,33),6960) entries=true := by
  apply check_from_cache sample ((5,33),6960) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 49 5 34
private theorem check4_1 : sample.check ((5,34),7070) entries=true := by
  apply check_from_cache sample ((5,34),7070) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 49 5 35
private theorem check4_2 : sample.check ((5,35),7175) entries=true := by
  apply check_from_cache sample ((5,35),7175) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 49 5 36
private theorem check4_3 : sample.check ((5,36),7240) entries=true := by
  apply check_from_cache sample ((5,36),7240) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 49 5 37
private theorem check4_4 : sample.check ((5,37),7297) entries=true := by
  apply check_from_cache sample ((5,37),7297) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 49 5 38
private theorem check4_5 : sample.check ((5,38),7312) entries=true := by
  apply check_from_cache sample ((5,38),7312) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 49 5 39
private theorem check4_6 : sample.check ((5,39),7316) entries=true := by
  apply check_from_cache sample ((5,39),7316) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 49 5 40
private theorem check4_7 : sample.check ((5,40),7276) entries=true := by
  apply check_from_cache sample ((5,40),7276) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 49 5 41
private theorem check4_8 : sample.check ((5,41),7222) entries=true := by
  apply check_from_cache sample ((5,41),7222) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 49 5 42
private theorem check4_9 : sample.check ((5,42),7122) entries=true := by
  apply check_from_cache sample ((5,42),7122) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 49 5 43
private theorem check4_10 : sample.check ((5,43),7005) entries=true := by
  apply check_from_cache sample ((5,43),7005) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 49 5 44
private theorem check4_11 : sample.check ((5,44),6840) entries=true := by
  apply check_from_cache sample ((5,44),6840) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,33),6960) entries && (sample.check ((5,34),7070) entries && (sample.check ((5,35),7175) entries && (sample.check ((5,36),7240) entries && (sample.check ((5,37),7297) entries && (sample.check ((5,38),7312) entries && (sample.check ((5,39),7316) entries && (sample.check ((5,40),7276) entries && (sample.check ((5,41),7222) entries && (sample.check ((5,42),7122) entries && (sample.check ((5,43),7005) entries && (sample.check ((5,44),6840) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N49
