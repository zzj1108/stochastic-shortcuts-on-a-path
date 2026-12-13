import Appendix.RC16Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N16
open Cert
private def cols7_0 : List Nat := columnHints% 16 8 10
private theorem check7_0 : sample.check ((8,10),54) entries=true := by
  apply check_from_cache sample ((8,10),54) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 16 8 11
private theorem check7_1 : sample.check ((8,11),90) entries=true := by
  apply check_from_cache sample ((8,11),90) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 16 8 12
private theorem check7_2 : sample.check ((8,12),121) entries=true := by
  apply check_from_cache sample ((8,12),121) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 16 8 13
private theorem check7_3 : sample.check ((8,13),132) entries=true := by
  apply check_from_cache sample ((8,13),132) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 16 8 14
private theorem check7_4 : sample.check ((8,14),135) entries=true := by
  apply check_from_cache sample ((8,14),135) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 16 8 15
private theorem check7_5 : sample.check ((8,15),116) entries=true := by
  apply check_from_cache sample ((8,15),116) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check7_6 : sample.check ((9,11),50) entries=true := by decide +kernel
private theorem check7_7 : sample.check ((9,12),80) entries=true := by decide +kernel
private def cols7_8 : List Nat := columnHints% 16 9 13
private theorem check7_8 : sample.check ((9,13),103) entries=true := by
  apply check_from_cache sample ((9,13),103) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 16 9 14
private theorem check7_9 : sample.check ((9,14),104) entries=true := by
  apply check_from_cache sample ((9,14),104) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check7_10 : sample.check ((9,15),95) entries=true := by decide +kernel
private theorem check7_11 : sample.check ((10,12),44) entries=true := by decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,10),54) entries && (sample.check ((8,11),90) entries && (sample.check ((8,12),121) entries && (sample.check ((8,13),132) entries && (sample.check ((8,14),135) entries && (sample.check ((8,15),116) entries && (sample.check ((9,11),50) entries && (sample.check ((9,12),80) entries && (sample.check ((9,13),103) entries && (sample.check ((9,14),104) entries && (sample.check ((9,15),95) entries && (sample.check ((10,12),44) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N16
