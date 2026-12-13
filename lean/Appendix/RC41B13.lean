import Appendix.RC41Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N41
open Cert
private def cols13_0 : List Nat := columnHints% 41 10 34
private theorem check13_0 : sample.check ((10,34),4334) entries=true := by
  apply check_from_cache sample ((10,34),4334) cols13_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_1 : List Nat := columnHints% 41 10 35
private theorem check13_1 : sample.check ((10,35),4268) entries=true := by
  apply check_from_cache sample ((10,35),4268) cols13_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_2 : List Nat := columnHints% 41 10 36
private theorem check13_2 : sample.check ((10,36),4185) entries=true := by
  apply check_from_cache sample ((10,36),4185) cols13_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_3 : List Nat := columnHints% 41 10 37
private theorem check13_3 : sample.check ((10,37),4056) entries=true := by
  apply check_from_cache sample ((10,37),4056) cols13_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_4 : List Nat := columnHints% 41 10 38
private theorem check13_4 : sample.check ((10,38),3907) entries=true := by
  apply check_from_cache sample ((10,38),3907) cols13_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_5 : List Nat := columnHints% 41 10 39
private theorem check13_5 : sample.check ((10,39),3710) entries=true := by
  apply check_from_cache sample ((10,39),3710) cols13_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check13_6 : sample.check ((11,25),3559) entries=true := by decide +kernel
private def cols13_7 : List Nat := columnHints% 41 11 26
private theorem check13_7 : sample.check ((11,26),3724) entries=true := by
  apply check_from_cache sample ((11,26),3724) cols13_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_8 : List Nat := columnHints% 41 11 27
private theorem check13_8 : sample.check ((11,27),3885) entries=true := by
  apply check_from_cache sample ((11,27),3885) cols13_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_9 : List Nat := columnHints% 41 11 28
private theorem check13_9 : sample.check ((11,28),4008) entries=true := by
  apply check_from_cache sample ((11,28),4008) cols13_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_10 : List Nat := columnHints% 41 11 29
private theorem check13_10 : sample.check ((11,29),4124) entries=true := by
  apply check_from_cache sample ((11,29),4124) cols13_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_11 : List Nat := columnHints% 41 11 30
private theorem check13_11 : sample.check ((11,30),4200) entries=true := by
  apply check_from_cache sample ((11,30),4200) cols13_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block13 : group13.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,34),4334) entries && (sample.check ((10,35),4268) entries && (sample.check ((10,36),4185) entries && (sample.check ((10,37),4056) entries && (sample.check ((10,38),3907) entries && (sample.check ((10,39),3710) entries && (sample.check ((11,25),3559) entries && (sample.check ((11,26),3724) entries && (sample.check ((11,27),3885) entries && (sample.check ((11,28),4008) entries && (sample.check ((11,29),4124) entries && (sample.check ((11,30),4200) entries && (true)))))))))))))=true
  simp only [check13_0,check13_1,check13_2,check13_3,check13_4,check13_5,check13_6,check13_7,check13_8,check13_9,check13_10,check13_11,Bool.true_and]
end Shortcuts.Appendix.N41
