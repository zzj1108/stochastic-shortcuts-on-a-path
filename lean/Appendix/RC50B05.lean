import Appendix.RC50Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N50
open Cert
private def cols5_0 : List Nat := columnHints% 50 4 43
private theorem check5_0 : sample.check ((4,43),7372) entries=true := by
  apply check_from_cache sample ((4,43),7372) cols5_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_1 : List Nat := columnHints% 50 4 44
private theorem check5_1 : sample.check ((4,44),7250) entries=true := by
  apply check_from_cache sample ((4,44),7250) cols5_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_2 : List Nat := columnHints% 50 4 45
private theorem check5_2 : sample.check ((4,45),7080) entries=true := by
  apply check_from_cache sample ((4,45),7080) cols5_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_3 : List Nat := columnHints% 50 4 46
private theorem check5_3 : sample.check ((4,46),6890) entries=true := by
  apply check_from_cache sample ((4,46),6890) cols5_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_4 : List Nat := columnHints% 50 4 47
private theorem check5_4 : sample.check ((4,47),6650) entries=true := by
  apply check_from_cache sample ((4,47),6650) cols5_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_5 : List Nat := columnHints% 50 5 29
private theorem check5_5 : sample.check ((5,29),6550) entries=true := by
  apply check_from_cache sample ((5,29),6550) cols5_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_6 : List Nat := columnHints% 50 5 30
private theorem check5_6 : sample.check ((5,30),6752) entries=true := by
  apply check_from_cache sample ((5,30),6752) cols5_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_7 : List Nat := columnHints% 50 5 31
private theorem check5_7 : sample.check ((5,31),6956) entries=true := by
  apply check_from_cache sample ((5,31),6956) cols5_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_8 : List Nat := columnHints% 50 5 32
private theorem check5_8 : sample.check ((5,32),7124) entries=true := by
  apply check_from_cache sample ((5,32),7124) cols5_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_9 : List Nat := columnHints% 50 5 33
private theorem check5_9 : sample.check ((5,33),7291) entries=true := by
  apply check_from_cache sample ((5,33),7291) cols5_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_10 : List Nat := columnHints% 50 5 34
private theorem check5_10 : sample.check ((5,34),7420) entries=true := by
  apply check_from_cache sample ((5,34),7420) cols5_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_11 : List Nat := columnHints% 50 5 35
private theorem check5_11 : sample.check ((5,35),7545) entries=true := by
  apply check_from_cache sample ((5,35),7545) cols5_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,43),7372) entries && (sample.check ((4,44),7250) entries && (sample.check ((4,45),7080) entries && (sample.check ((4,46),6890) entries && (sample.check ((4,47),6650) entries && (sample.check ((5,29),6550) entries && (sample.check ((5,30),6752) entries && (sample.check ((5,31),6956) entries && (sample.check ((5,32),7124) entries && (sample.check ((5,33),7291) entries && (sample.check ((5,34),7420) entries && (sample.check ((5,35),7545) entries && (true)))))))))))))=true
  simp only [check5_0,check5_1,check5_2,check5_3,check5_4,check5_5,check5_6,check5_7,check5_8,check5_9,check5_10,check5_11,Bool.true_and]
end Shortcuts.Appendix.N50
