import Appendix.RC20Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N20
open Cert
private def cols6_0 : List Nat := columnHints% 20 4 13
private theorem check6_0 : sample.check ((4,13),432) entries=true := by
  apply check_from_cache sample ((4,13),432) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_1 : List Nat := columnHints% 20 4 14
private theorem check6_1 : sample.check ((4,14),460) entries=true := by
  apply check_from_cache sample ((4,14),460) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_2 : List Nat := columnHints% 20 4 15
private theorem check6_2 : sample.check ((4,15),470) entries=true := by
  apply check_from_cache sample ((4,15),470) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_3 : List Nat := columnHints% 20 4 16
private theorem check6_3 : sample.check ((4,16),475) entries=true := by
  apply check_from_cache sample ((4,16),475) cols6_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_4 : List Nat := columnHints% 20 4 17
private theorem check6_4 : sample.check ((4,17),460) entries=true := by
  apply check_from_cache sample ((4,17),460) cols6_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_5 : List Nat := columnHints% 20 4 18
private theorem check6_5 : sample.check ((4,18),437) entries=true := by
  apply check_from_cache sample ((4,18),437) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 20 4 19
private theorem check6_6 : sample.check ((4,19),392) entries=true := by
  apply check_from_cache sample ((4,19),392) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 20 5 7
private theorem check6_7 : sample.check ((5,7),78) entries=true := by
  apply check_from_cache sample ((5,7),78) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_8 : List Nat := columnHints% 20 5 8
private theorem check6_8 : sample.check ((5,8),144) entries=true := by
  apply check_from_cache sample ((5,8),144) cols6_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_9 : List Nat := columnHints% 20 5 9
private theorem check6_9 : sample.check ((5,9),215) entries=true := by
  apply check_from_cache sample ((5,9),215) cols6_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_10 : List Nat := columnHints% 20 5 10
private theorem check6_10 : sample.check ((5,10),272) entries=true := by
  apply check_from_cache sample ((5,10),272) cols6_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_11 : List Nat := columnHints% 20 5 11
private theorem check6_11 : sample.check ((5,11),331) entries=true := by
  apply check_from_cache sample ((5,11),331) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,13),432) entries && (sample.check ((4,14),460) entries && (sample.check ((4,15),470) entries && (sample.check ((4,16),475) entries && (sample.check ((4,17),460) entries && (sample.check ((4,18),437) entries && (sample.check ((4,19),392) entries && (sample.check ((5,7),78) entries && (sample.check ((5,8),144) entries && (sample.check ((5,9),215) entries && (sample.check ((5,10),272) entries && (sample.check ((5,11),331) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N20
