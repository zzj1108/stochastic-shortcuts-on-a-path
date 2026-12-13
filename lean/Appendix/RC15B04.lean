import Appendix.RC15Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N15
open Cert
private def cols4_0 : List Nat := columnHints% 15 4 8
private theorem check4_0 : sample.check ((4,8),117) entries=true := by
  apply check_from_cache sample ((4,8),117) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_1 : List Nat := columnHints% 15 4 9
private theorem check4_1 : sample.check ((4,9),142) entries=true := by
  apply check_from_cache sample ((4,9),142) cols4_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_2 : List Nat := columnHints% 15 4 10
private theorem check4_2 : sample.check ((4,10),166) entries=true := by
  apply check_from_cache sample ((4,10),166) cols4_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_3 : List Nat := columnHints% 15 4 11
private theorem check4_3 : sample.check ((4,11),176) entries=true := by
  apply check_from_cache sample ((4,11),176) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 15 4 12
private theorem check4_4 : sample.check ((4,12),182) entries=true := by
  apply check_from_cache sample ((4,12),182) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 15 4 13
private theorem check4_5 : sample.check ((4,13),172) entries=true := by
  apply check_from_cache sample ((4,13),172) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 15 4 14
private theorem check4_6 : sample.check ((4,14),155) entries=true := by
  apply check_from_cache sample ((4,14),155) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 15 5 7
private theorem check4_7 : sample.check ((5,7),48) entries=true := by
  apply check_from_cache sample ((5,7),48) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 15 5 8
private theorem check4_8 : sample.check ((5,8),84) entries=true := by
  apply check_from_cache sample ((5,8),84) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 15 5 9
private theorem check4_9 : sample.check ((5,9),120) entries=true := by
  apply check_from_cache sample ((5,9),120) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 15 5 10
private theorem check4_10 : sample.check ((5,10),142) entries=true := by
  apply check_from_cache sample ((5,10),142) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 15 5 11
private theorem check4_11 : sample.check ((5,11),161) entries=true := by
  apply check_from_cache sample ((5,11),161) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,8),117) entries && (sample.check ((4,9),142) entries && (sample.check ((4,10),166) entries && (sample.check ((4,11),176) entries && (sample.check ((4,12),182) entries && (sample.check ((4,13),172) entries && (sample.check ((4,14),155) entries && (sample.check ((5,7),48) entries && (sample.check ((5,8),84) entries && (sample.check ((5,9),120) entries && (sample.check ((5,10),142) entries && (sample.check ((5,11),161) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N15
