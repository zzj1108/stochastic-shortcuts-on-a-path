import Appendix.RC15Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N15
open Cert
private def cols5_0 : List Nat := columnHints% 15 5 12
private theorem check5_0 : sample.check ((5,12),164) entries=true := by
  apply check_from_cache sample ((5,12),164) cols5_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_1 : List Nat := columnHints% 15 5 13
private theorem check5_1 : sample.check ((5,13),161) entries=true := by
  apply check_from_cache sample ((5,13),161) cols5_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_2 : List Nat := columnHints% 15 5 14
private theorem check5_2 : sample.check ((5,14),140) entries=true := by
  apply check_from_cache sample ((5,14),140) cols5_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check5_3 : sample.check ((6,8),49) entries=true := by decide +kernel
private def cols5_4 : List Nat := columnHints% 15 6 9
private theorem check5_4 : sample.check ((6,9),84) entries=true := by
  apply check_from_cache sample ((6,9),84) cols5_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_5 : List Nat := columnHints% 15 6 10
private theorem check5_5 : sample.check ((6,10),117) entries=true := by
  apply check_from_cache sample ((6,10),117) cols5_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_6 : List Nat := columnHints% 15 6 11
private theorem check5_6 : sample.check ((6,11),134) entries=true := by
  apply check_from_cache sample ((6,11),134) cols5_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_7 : List Nat := columnHints% 15 6 12
private theorem check5_7 : sample.check ((6,12),146) entries=true := by
  apply check_from_cache sample ((6,12),146) cols5_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_8 : List Nat := columnHints% 15 6 13
private theorem check5_8 : sample.check ((6,13),140) entries=true := by
  apply check_from_cache sample ((6,13),140) cols5_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_9 : List Nat := columnHints% 15 6 14
private theorem check5_9 : sample.check ((6,14),126) entries=true := by
  apply check_from_cache sample ((6,14),126) cols5_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check5_10 : sample.check ((7,9),48) entries=true := by decide +kernel
private theorem check5_11 : sample.check ((7,10),80) entries=true := by decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,12),164) entries && (sample.check ((5,13),161) entries && (sample.check ((5,14),140) entries && (sample.check ((6,8),49) entries && (sample.check ((6,9),84) entries && (sample.check ((6,10),117) entries && (sample.check ((6,11),134) entries && (sample.check ((6,12),146) entries && (sample.check ((6,13),140) entries && (sample.check ((6,14),126) entries && (sample.check ((7,9),48) entries && (sample.check ((7,10),80) entries && (true)))))))))))))=true
  simp only [check5_0,check5_1,check5_2,check5_3,check5_4,check5_5,check5_6,check5_7,check5_8,check5_9,check5_10,check5_11,Bool.true_and]
end Shortcuts.Appendix.N15
