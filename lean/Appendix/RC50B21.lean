import Appendix.RC50Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N50
open Cert
private def cols21_0 : List Nat := columnHints% 50 14 34
private theorem check21_0 : sample.check ((14,34),7275) entries=true := by
  apply check_from_cache sample ((14,34),7275) cols21_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_1 : List Nat := columnHints% 50 14 35
private theorem check21_1 : sample.check ((14,35),7440) entries=true := by
  apply check_from_cache sample ((14,35),7440) cols21_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_2 : List Nat := columnHints% 50 14 36
private theorem check21_2 : sample.check ((14,36),7595) entries=true := by
  apply check_from_cache sample ((14,36),7595) cols21_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_3 : List Nat := columnHints% 50 14 37
private theorem check21_3 : sample.check ((14,37),7700) entries=true := by
  apply check_from_cache sample ((14,37),7700) cols21_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_4 : List Nat := columnHints% 50 14 38
private theorem check21_4 : sample.check ((14,38),7792) entries=true := by
  apply check_from_cache sample ((14,38),7792) cols21_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_5 : List Nat := columnHints% 50 14 39
private theorem check21_5 : sample.check ((14,39),7832) entries=true := by
  apply check_from_cache sample ((14,39),7832) cols21_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_6 : List Nat := columnHints% 50 14 40
private theorem check21_6 : sample.check ((14,40),7856) entries=true := by
  apply check_from_cache sample ((14,40),7856) cols21_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_7 : List Nat := columnHints% 50 14 41
private theorem check21_7 : sample.check ((14,41),7826) entries=true := by
  apply check_from_cache sample ((14,41),7826) cols21_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_8 : List Nat := columnHints% 50 14 42
private theorem check21_8 : sample.check ((14,42),7777) entries=true := by
  apply check_from_cache sample ((14,42),7777) cols21_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_9 : List Nat := columnHints% 50 14 43
private theorem check21_9 : sample.check ((14,43),7672) entries=true := by
  apply check_from_cache sample ((14,43),7672) cols21_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_10 : List Nat := columnHints% 50 14 44
private theorem check21_10 : sample.check ((14,44),7545) entries=true := by
  apply check_from_cache sample ((14,44),7545) cols21_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols21_11 : List Nat := columnHints% 50 14 45
private theorem check21_11 : sample.check ((14,45),7360) entries=true := by
  apply check_from_cache sample ((14,45),7360) cols21_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block21 : group21.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((14,34),7275) entries && (sample.check ((14,35),7440) entries && (sample.check ((14,36),7595) entries && (sample.check ((14,37),7700) entries && (sample.check ((14,38),7792) entries && (sample.check ((14,39),7832) entries && (sample.check ((14,40),7856) entries && (sample.check ((14,41),7826) entries && (sample.check ((14,42),7777) entries && (sample.check ((14,43),7672) entries && (sample.check ((14,44),7545) entries && (sample.check ((14,45),7360) entries && (true)))))))))))))=true
  simp only [check21_0,check21_1,check21_2,check21_3,check21_4,check21_5,check21_6,check21_7,check21_8,check21_9,check21_10,check21_11,Bool.true_and]
end Shortcuts.Appendix.N50
