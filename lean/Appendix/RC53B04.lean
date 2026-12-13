import Appendix.RC53Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N53
open Cert
private def cols4_0 : List Nat := columnHints% 53 5 44
private theorem check4_0 : sample.check ((5,44),9120) entries=true := by
  apply check_from_cache sample ((5,44),9120) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 53 5 45
private theorem check4_1 : sample.check ((5,45),9035) entries=true := by
  apply check_from_cache sample ((5,45),9035) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 53 5 46
private theorem check4_2 : sample.check ((5,46),8900) entries=true := by
  apply check_from_cache sample ((5,46),8900) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 53 5 47
private theorem check4_3 : sample.check ((5,47),8746) entries=true := by
  apply check_from_cache sample ((5,47),8746) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 53 5 48
private theorem check4_4 : sample.check ((5,48),8540) entries=true := by
  apply check_from_cache sample ((5,48),8540) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 53 5 49
private theorem check4_5 : sample.check ((5,49),8312) entries=true := by
  apply check_from_cache sample ((5,49),8312) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 53 6 32
private theorem check4_6 : sample.check ((6,32),8213) entries=true := by
  apply check_from_cache sample ((6,32),8213) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 53 6 33
private theorem check4_7 : sample.check ((6,33),8424) entries=true := by
  apply check_from_cache sample ((6,33),8424) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 53 6 34
private theorem check4_8 : sample.check ((6,34),8635) entries=true := by
  apply check_from_cache sample ((6,34),8635) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 53 6 35
private theorem check4_9 : sample.check ((6,35),8806) entries=true := by
  apply check_from_cache sample ((6,35),8806) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 53 6 36
private theorem check4_10 : sample.check ((6,36),8974) entries=true := by
  apply check_from_cache sample ((6,36),8974) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 53 6 37
private theorem check4_11 : sample.check ((6,37),9100) entries=true := by
  apply check_from_cache sample ((6,37),9100) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,44),9120) entries && (sample.check ((5,45),9035) entries && (sample.check ((5,46),8900) entries && (sample.check ((5,47),8746) entries && (sample.check ((5,48),8540) entries && (sample.check ((5,49),8312) entries && (sample.check ((6,32),8213) entries && (sample.check ((6,33),8424) entries && (sample.check ((6,34),8635) entries && (sample.check ((6,35),8806) entries && (sample.check ((6,36),8974) entries && (sample.check ((6,37),9100) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N53
