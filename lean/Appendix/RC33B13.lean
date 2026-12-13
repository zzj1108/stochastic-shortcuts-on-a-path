import Appendix.RC33Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N33
open Cert
private theorem check13_0 : sample.check ((11,21),1694) entries=true := by decide +kernel
private theorem check13_1 : sample.check ((11,22),1800) entries=true := by decide +kernel
private def cols13_2 : List Nat := columnHints% 33 11 23
private theorem check13_2 : sample.check ((11,23),1900) entries=true := by
  apply check_from_cache sample ((11,23),1900) cols13_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_3 : List Nat := columnHints% 33 11 24
private theorem check13_3 : sample.check ((11,24),1966) entries=true := by
  apply check_from_cache sample ((11,24),1966) cols13_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_4 : List Nat := columnHints% 33 11 25
private theorem check13_4 : sample.check ((11,25),2023) entries=true := by
  apply check_from_cache sample ((11,25),2023) cols13_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_5 : List Nat := columnHints% 33 11 26
private theorem check13_5 : sample.check ((11,26),2044) entries=true := by
  apply check_from_cache sample ((11,26),2044) cols13_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_6 : List Nat := columnHints% 33 11 27
private theorem check13_6 : sample.check ((11,27),2053) entries=true := by
  apply check_from_cache sample ((11,27),2053) cols13_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_7 : List Nat := columnHints% 33 11 28
private theorem check13_7 : sample.check ((11,28),2024) entries=true := by
  apply check_from_cache sample ((11,28),2024) cols13_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_8 : List Nat := columnHints% 33 11 29
private theorem check13_8 : sample.check ((11,29),1980) entries=true := by
  apply check_from_cache sample ((11,29),1980) cols13_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check13_9 : sample.check ((11,30),1896) entries=true := by decide +kernel
private theorem check13_10 : sample.check ((11,31),1794) entries=true := by decide +kernel
private theorem check13_11 : sample.check ((11,32),1650) entries=true := by decide +kernel
theorem block13 : group13.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,21),1694) entries && (sample.check ((11,22),1800) entries && (sample.check ((11,23),1900) entries && (sample.check ((11,24),1966) entries && (sample.check ((11,25),2023) entries && (sample.check ((11,26),2044) entries && (sample.check ((11,27),2053) entries && (sample.check ((11,28),2024) entries && (sample.check ((11,29),1980) entries && (sample.check ((11,30),1896) entries && (sample.check ((11,31),1794) entries && (sample.check ((11,32),1650) entries && (true)))))))))))))=true
  simp only [check13_0,check13_1,check13_2,check13_3,check13_4,check13_5,check13_6,check13_7,check13_8,check13_9,check13_10,check13_11,Bool.true_and]
end Shortcuts.Appendix.N33
