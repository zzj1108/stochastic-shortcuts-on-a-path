import Appendix.RC49Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N49
open Cert
private def cols7_0 : List Nat := columnHints% 49 7 33
private theorem check7_0 : sample.check ((7,33),7162) entries=true := by
  apply check_from_cache sample ((7,33),7162) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 49 7 34
private theorem check7_1 : sample.check ((7,34),7280) entries=true := by
  apply check_from_cache sample ((7,34),7280) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 49 7 35
private theorem check7_2 : sample.check ((7,35),7392) entries=true := by
  apply check_from_cache sample ((7,35),7392) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 49 7 36
private theorem check7_3 : sample.check ((7,36),7462) entries=true := by
  apply check_from_cache sample ((7,36),7462) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 49 7 37
private theorem check7_4 : sample.check ((7,37),7523) entries=true := by
  apply check_from_cache sample ((7,37),7523) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 49 7 38
private theorem check7_5 : sample.check ((7,38),7540) entries=true := by
  apply check_from_cache sample ((7,38),7540) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_6 : List Nat := columnHints% 49 7 39
private theorem check7_6 : sample.check ((7,39),7545) entries=true := by
  apply check_from_cache sample ((7,39),7545) cols7_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_7 : List Nat := columnHints% 49 7 40
private theorem check7_7 : sample.check ((7,40),7504) entries=true := by
  apply check_from_cache sample ((7,40),7504) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 49 7 41
private theorem check7_8 : sample.check ((7,41),7448) entries=true := by
  apply check_from_cache sample ((7,41),7448) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 49 7 42
private theorem check7_9 : sample.check ((7,42),7344) entries=true := by
  apply check_from_cache sample ((7,42),7344) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 49 7 43
private theorem check7_10 : sample.check ((7,43),7222) entries=true := by
  apply check_from_cache sample ((7,43),7222) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 49 7 44
private theorem check7_11 : sample.check ((7,44),7050) entries=true := by
  apply check_from_cache sample ((7,44),7050) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,33),7162) entries && (sample.check ((7,34),7280) entries && (sample.check ((7,35),7392) entries && (sample.check ((7,36),7462) entries && (sample.check ((7,37),7523) entries && (sample.check ((7,38),7540) entries && (sample.check ((7,39),7545) entries && (sample.check ((7,40),7504) entries && (sample.check ((7,41),7448) entries && (sample.check ((7,42),7344) entries && (sample.check ((7,43),7222) entries && (sample.check ((7,44),7050) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N49
