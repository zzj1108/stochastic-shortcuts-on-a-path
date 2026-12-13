import Appendix.RC44Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N44
open Cert
private def cols16_0 : List Nat := columnHints% 44 10 37
private theorem check16_0 : sample.check ((10,37),5382) entries=true := by
  apply check_from_cache sample ((10,37),5382) cols16_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_1 : List Nat := columnHints% 44 10 38
private theorem check16_1 : sample.check ((10,38),5305) entries=true := by
  apply check_from_cache sample ((10,38),5305) cols16_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_2 : List Nat := columnHints% 44 10 39
private theorem check16_2 : sample.check ((10,39),5180) entries=true := by
  apply check_from_cache sample ((10,39),5180) cols16_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_3 : List Nat := columnHints% 44 10 40
private theorem check16_3 : sample.check ((10,40),5035) entries=true := by
  apply check_from_cache sample ((10,40),5035) cols16_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_4 : List Nat := columnHints% 44 10 41
private theorem check16_4 : sample.check ((10,41),4840) entries=true := by
  apply check_from_cache sample ((10,41),4840) cols16_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_5 : List Nat := columnHints% 44 10 42
private theorem check16_5 : sample.check ((10,42),4622) entries=true := by
  apply check_from_cache sample ((10,42),4622) cols16_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_6 : List Nat := columnHints% 44 10 43
private theorem check16_6 : sample.check ((10,43),4352) entries=true := by
  apply check_from_cache sample ((10,43),4352) cols16_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check16_7 : sample.check ((11,25),4135) entries=true := by decide +kernel
private def cols16_8 : List Nat := columnHints% 44 11 26
private theorem check16_8 : sample.check ((11,26),4354) entries=true := by
  apply check_from_cache sample ((11,26),4354) cols16_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_9 : List Nat := columnHints% 44 11 27
private theorem check16_9 : sample.check ((11,27),4572) entries=true := by
  apply check_from_cache sample ((11,27),4572) cols16_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_10 : List Nat := columnHints% 44 11 28
private theorem check16_10 : sample.check ((11,28),4752) entries=true := by
  apply check_from_cache sample ((11,28),4752) cols16_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_11 : List Nat := columnHints% 44 11 29
private theorem check16_11 : sample.check ((11,29),4928) entries=true := by
  apply check_from_cache sample ((11,29),4928) cols16_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block16 : group16.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,37),5382) entries && (sample.check ((10,38),5305) entries && (sample.check ((10,39),5180) entries && (sample.check ((10,40),5035) entries && (sample.check ((10,41),4840) entries && (sample.check ((10,42),4622) entries && (sample.check ((10,43),4352) entries && (sample.check ((11,25),4135) entries && (sample.check ((11,26),4354) entries && (sample.check ((11,27),4572) entries && (sample.check ((11,28),4752) entries && (sample.check ((11,29),4928) entries && (true)))))))))))))=true
  simp only [check16_0,check16_1,check16_2,check16_3,check16_4,check16_5,check16_6,check16_7,check16_8,check16_9,check16_10,check16_11,Bool.true_and]
end Shortcuts.Appendix.N44
