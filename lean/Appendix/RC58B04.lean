import Appendix.RC58Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N58
open Cert
private def cols4_0 : List Nat := columnHints% 58 5 43
private theorem check4_0 : sample.check ((5,43),11919) entries=true := by
  apply check_from_cache sample ((5,43),11919) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 58 5 44
private theorem check4_1 : sample.check ((5,44),11970) entries=true := by
  apply check_from_cache sample ((5,44),11970) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 58 5 45
private theorem check4_2 : sample.check ((5,45),12010) entries=true := by
  apply check_from_cache sample ((5,45),12010) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 58 5 46
private theorem check4_3 : sample.check ((5,46),12000) entries=true := by
  apply check_from_cache sample ((5,46),12000) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 58 5 47
private theorem check4_4 : sample.check ((5,47),11976) entries=true := by
  apply check_from_cache sample ((5,47),11976) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 58 5 48
private theorem check4_5 : sample.check ((5,48),11900) entries=true := by
  apply check_from_cache sample ((5,48),11900) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 58 5 49
private theorem check4_6 : sample.check ((5,49),11807) entries=true := by
  apply check_from_cache sample ((5,49),11807) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 58 5 50
private theorem check4_7 : sample.check ((5,50),11660) entries=true := by
  apply check_from_cache sample ((5,50),11660) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 58 5 51
private theorem check4_8 : sample.check ((5,51),11493) entries=true := by
  apply check_from_cache sample ((5,51),11493) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 58 5 52
private theorem check4_9 : sample.check ((5,52),11270) entries=true := by
  apply check_from_cache sample ((5,52),11270) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 58 5 53
private theorem check4_10 : sample.check ((5,53),11024) entries=true := by
  apply check_from_cache sample ((5,53),11024) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 58 5 54
private theorem check4_11 : sample.check ((5,54),10720) entries=true := by
  apply check_from_cache sample ((5,54),10720) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,43),11919) entries && (sample.check ((5,44),11970) entries && (sample.check ((5,45),12010) entries && (sample.check ((5,46),12000) entries && (sample.check ((5,47),11976) entries && (sample.check ((5,48),11900) entries && (sample.check ((5,49),11807) entries && (sample.check ((5,50),11660) entries && (sample.check ((5,51),11493) entries && (sample.check ((5,52),11270) entries && (sample.check ((5,53),11024) entries && (sample.check ((5,54),10720) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N58
