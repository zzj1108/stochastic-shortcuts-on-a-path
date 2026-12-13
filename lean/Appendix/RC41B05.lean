import Appendix.RC41Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N41
open Cert
private def cols5_0 : List Nat := columnHints% 41 5 24
private theorem check5_0 : sample.check ((5,24),3660) entries=true := by
  apply check_from_cache sample ((5,24),3660) cols5_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_1 : List Nat := columnHints% 41 5 25
private theorem check5_1 : sample.check ((5,25),3810) entries=true := by
  apply check_from_cache sample ((5,25),3810) cols5_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_2 : List Nat := columnHints% 41 5 26
private theorem check5_2 : sample.check ((5,26),3930) entries=true := by
  apply check_from_cache sample ((5,26),3930) cols5_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_3 : List Nat := columnHints% 41 5 27
private theorem check5_3 : sample.check ((5,27),4049) entries=true := by
  apply check_from_cache sample ((5,27),4049) cols5_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_4 : List Nat := columnHints% 41 5 28
private theorem check5_4 : sample.check ((5,28),4136) entries=true := by
  apply check_from_cache sample ((5,28),4136) cols5_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_5 : List Nat := columnHints% 41 5 29
private theorem check5_5 : sample.check ((5,29),4219) entries=true := by
  apply check_from_cache sample ((5,29),4219) cols5_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_6 : List Nat := columnHints% 41 5 30
private theorem check5_6 : sample.check ((5,30),4268) entries=true := by
  apply check_from_cache sample ((5,30),4268) cols5_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_7 : List Nat := columnHints% 41 5 31
private theorem check5_7 : sample.check ((5,31),4310) entries=true := by
  apply check_from_cache sample ((5,31),4310) cols5_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_8 : List Nat := columnHints% 41 5 32
private theorem check5_8 : sample.check ((5,32),4316) entries=true := by
  apply check_from_cache sample ((5,32),4316) cols5_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_9 : List Nat := columnHints% 41 5 33
private theorem check5_9 : sample.check ((5,33),4312) entries=true := by
  apply check_from_cache sample ((5,33),4312) cols5_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_10 : List Nat := columnHints% 41 5 34
private theorem check5_10 : sample.check ((5,34),4270) entries=true := by
  apply check_from_cache sample ((5,34),4270) cols5_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_11 : List Nat := columnHints% 41 5 35
private theorem check5_11 : sample.check ((5,35),4215) entries=true := by
  apply check_from_cache sample ((5,35),4215) cols5_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,24),3660) entries && (sample.check ((5,25),3810) entries && (sample.check ((5,26),3930) entries && (sample.check ((5,27),4049) entries && (sample.check ((5,28),4136) entries && (sample.check ((5,29),4219) entries && (sample.check ((5,30),4268) entries && (sample.check ((5,31),4310) entries && (sample.check ((5,32),4316) entries && (sample.check ((5,33),4312) entries && (sample.check ((5,34),4270) entries && (sample.check ((5,35),4215) entries && (true)))))))))))))=true
  simp only [check5_0,check5_1,check5_2,check5_3,check5_4,check5_5,check5_6,check5_7,check5_8,check5_9,check5_10,check5_11,Bool.true_and]
end Shortcuts.Appendix.N41
