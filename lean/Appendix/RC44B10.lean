import Appendix.RC44Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N44
open Cert
private def cols10_0 : List Nat := columnHints% 44 7 24
private theorem check10_0 : sample.check ((7,24),4240) entries=true := by
  apply check_from_cache sample ((7,24),4240) cols10_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_1 : List Nat := columnHints% 44 7 25
private theorem check10_1 : sample.check ((7,25),4452) entries=true := by
  apply check_from_cache sample ((7,25),4452) cols10_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_2 : List Nat := columnHints% 44 7 26
private theorem check10_2 : sample.check ((7,26),4632) entries=true := by
  apply check_from_cache sample ((7,26),4632) cols10_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_3 : List Nat := columnHints% 44 7 27
private theorem check10_3 : sample.check ((7,27),4813) entries=true := by
  apply check_from_cache sample ((7,27),4813) cols10_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_4 : List Nat := columnHints% 44 7 28
private theorem check10_4 : sample.check ((7,28),4960) entries=true := by
  apply check_from_cache sample ((7,28),4960) cols10_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_5 : List Nat := columnHints% 44 7 29
private theorem check10_5 : sample.check ((7,29),5105) entries=true := by
  apply check_from_cache sample ((7,29),5105) cols10_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_6 : List Nat := columnHints% 44 7 30
private theorem check10_6 : sample.check ((7,30),5214) entries=true := by
  apply check_from_cache sample ((7,30),5214) cols10_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_7 : List Nat := columnHints% 44 7 31
private theorem check10_7 : sample.check ((7,31),5318) entries=true := by
  apply check_from_cache sample ((7,31),5318) cols10_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_8 : List Nat := columnHints% 44 7 32
private theorem check10_8 : sample.check ((7,32),5384) entries=true := by
  apply check_from_cache sample ((7,32),5384) cols10_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_9 : List Nat := columnHints% 44 7 33
private theorem check10_9 : sample.check ((7,33),5442) entries=true := by
  apply check_from_cache sample ((7,33),5442) cols10_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_10 : List Nat := columnHints% 44 7 34
private theorem check10_10 : sample.check ((7,34),5460) entries=true := by
  apply check_from_cache sample ((7,34),5460) cols10_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_11 : List Nat := columnHints% 44 7 35
private theorem check10_11 : sample.check ((7,35),5467) entries=true := by
  apply check_from_cache sample ((7,35),5467) cols10_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block10 : group10.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,24),4240) entries && (sample.check ((7,25),4452) entries && (sample.check ((7,26),4632) entries && (sample.check ((7,27),4813) entries && (sample.check ((7,28),4960) entries && (sample.check ((7,29),5105) entries && (sample.check ((7,30),5214) entries && (sample.check ((7,31),5318) entries && (sample.check ((7,32),5384) entries && (sample.check ((7,33),5442) entries && (sample.check ((7,34),5460) entries && (sample.check ((7,35),5467) entries && (true)))))))))))))=true
  simp only [check10_0,check10_1,check10_2,check10_3,check10_4,check10_5,check10_6,check10_7,check10_8,check10_9,check10_10,check10_11,Bool.true_and]
end Shortcuts.Appendix.N44
