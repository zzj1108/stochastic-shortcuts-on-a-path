import Appendix.RC13Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N13
open Cert
private def cols4_0 : List Nat := columnHints% 13 5 10
private theorem check4_0 : sample.check ((5,10),90) entries=true := by
  apply check_from_cache sample ((5,10),90) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 13 5 11
private theorem check4_1 : sample.check ((5,11),93) entries=true := by
  apply check_from_cache sample ((5,11),93) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 13 5 12
private theorem check4_2 : sample.check ((5,12),80) entries=true := by
  apply check_from_cache sample ((5,12),80) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check4_3 : sample.check ((6,8),35) entries=true := by decide +kernel
private def cols4_4 : List Nat := columnHints% 13 6 9
private theorem check4_4 : sample.check ((6,9),56) entries=true := by
  apply check_from_cache sample ((6,9),56) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 13 6 10
private theorem check4_5 : sample.check ((6,10),73) entries=true := by
  apply check_from_cache sample ((6,10),73) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 13 6 11
private theorem check4_6 : sample.check ((6,11),74) entries=true := by
  apply check_from_cache sample ((6,11),74) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 13 6 12
private theorem check4_7 : sample.check ((6,12),68) entries=true := by
  apply check_from_cache sample ((6,12),68) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check4_8 : sample.check ((7,9),32) entries=true := by decide +kernel
private theorem check4_9 : sample.check ((7,10),48) entries=true := by decide +kernel
private theorem check4_10 : sample.check ((7,11),58) entries=true := by decide +kernel
private theorem check4_11 : sample.check ((7,12),50) entries=true := by decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,10),90) entries && (sample.check ((5,11),93) entries && (sample.check ((5,12),80) entries && (sample.check ((6,8),35) entries && (sample.check ((6,9),56) entries && (sample.check ((6,10),73) entries && (sample.check ((6,11),74) entries && (sample.check ((6,12),68) entries && (sample.check ((7,9),32) entries && (sample.check ((7,10),48) entries && (sample.check ((7,11),58) entries && (sample.check ((7,12),50) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N13
