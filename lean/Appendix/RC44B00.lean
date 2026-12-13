import Appendix.RC44Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N44
open Cert
private def cols0_0 : List Nat := columnHints% 44 0 30
private theorem check0_0 : sample.check ((0,30),4165) entries=true := by
  apply check_from_cache sample ((0,30),4165) cols0_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_1 : List Nat := columnHints% 44 0 31
private theorem check0_1 : sample.check ((0,31),4240) entries=true := by
  apply check_from_cache sample ((0,31),4240) cols0_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_2 : List Nat := columnHints% 44 0 32
private theorem check0_2 : sample.check ((0,32),4312) entries=true := by
  apply check_from_cache sample ((0,32),4312) cols0_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_3 : List Nat := columnHints% 44 0 33
private theorem check0_3 : sample.check ((0,33),4352) entries=true := by
  apply check_from_cache sample ((0,33),4352) cols0_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_4 : List Nat := columnHints% 44 0 34
private theorem check0_4 : sample.check ((0,34),4386) entries=true := by
  apply check_from_cache sample ((0,34),4386) cols0_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_5 : List Nat := columnHints% 44 0 35
private theorem check0_5 : sample.check ((0,35),4386) entries=true := by
  apply check_from_cache sample ((0,35),4386) cols0_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_6 : List Nat := columnHints% 44 0 36
private theorem check0_6 : sample.check ((0,36),4377) entries=true := by
  apply check_from_cache sample ((0,36),4377) cols0_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_7 : List Nat := columnHints% 44 0 37
private theorem check0_7 : sample.check ((0,37),4332) entries=true := by
  apply check_from_cache sample ((0,37),4332) cols0_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_8 : List Nat := columnHints% 44 0 38
private theorem check0_8 : sample.check ((0,38),4275) entries=true := by
  apply check_from_cache sample ((0,38),4275) cols0_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_9 : List Nat := columnHints% 44 0 39
private theorem check0_9 : sample.check ((0,39),4180) entries=true := by
  apply check_from_cache sample ((0,39),4180) cols0_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_10 : List Nat := columnHints% 44 1 27
private theorem check0_10 : sample.check ((1,27),4092) entries=true := by
  apply check_from_cache sample ((1,27),4092) cols0_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_11 : List Nat := columnHints% 44 1 28
private theorem check0_11 : sample.check ((1,28),4212) entries=true := by
  apply check_from_cache sample ((1,28),4212) cols0_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block0 : group0.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((0,30),4165) entries && (sample.check ((0,31),4240) entries && (sample.check ((0,32),4312) entries && (sample.check ((0,33),4352) entries && (sample.check ((0,34),4386) entries && (sample.check ((0,35),4386) entries && (sample.check ((0,36),4377) entries && (sample.check ((0,37),4332) entries && (sample.check ((0,38),4275) entries && (sample.check ((0,39),4180) entries && (sample.check ((1,27),4092) entries && (sample.check ((1,28),4212) entries && (true)))))))))))))=true
  simp only [check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,Bool.true_and]
end Shortcuts.Appendix.N44
