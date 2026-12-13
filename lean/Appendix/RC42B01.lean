import Appendix.RC42Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N42
open Cert
private def cols1_0 : List Nat := columnHints% 42 5 35
private theorem check1_0 : sample.check ((5,35),4585) entries=true := by
  apply check_from_cache sample ((5,35),4585) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 42 5 36
private theorem check1_1 : sample.check ((5,36),4510) entries=true := by
  apply check_from_cache sample ((5,36),4510) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 42 6 29
private theorem check1_2 : sample.check ((6,29),4532) entries=true := by
  apply check_from_cache sample ((6,29),4532) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 42 6 30
private theorem check1_3 : sample.check ((6,30),4616) entries=true := by
  apply check_from_cache sample ((6,30),4616) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 42 6 31
private theorem check1_4 : sample.check ((6,31),4664) entries=true := by
  apply check_from_cache sample ((6,31),4664) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 42 6 32
private theorem check1_5 : sample.check ((6,32),4704) entries=true := by
  apply check_from_cache sample ((6,32),4704) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 42 6 33
private theorem check1_6 : sample.check ((6,33),4706) entries=true := by
  apply check_from_cache sample ((6,33),4706) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 42 6 34
private theorem check1_7 : sample.check ((6,34),4697) entries=true := by
  apply check_from_cache sample ((6,34),4697) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 42 6 35
private theorem check1_8 : sample.check ((6,35),4648) entries=true := by
  apply check_from_cache sample ((6,35),4648) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 42 6 36
private theorem check1_9 : sample.check ((6,36),4585) entries=true := by
  apply check_from_cache sample ((6,36),4585) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check1_10 : sample.check ((6,37),4480) entries=true := by decide +kernel
private theorem check1_11 : sample.check ((7,28),4460) entries=true := by decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,35),4585) entries && (sample.check ((5,36),4510) entries && (sample.check ((6,29),4532) entries && (sample.check ((6,30),4616) entries && (sample.check ((6,31),4664) entries && (sample.check ((6,32),4704) entries && (sample.check ((6,33),4706) entries && (sample.check ((6,34),4697) entries && (sample.check ((6,35),4648) entries && (sample.check ((6,36),4585) entries && (sample.check ((6,37),4480) entries && (sample.check ((7,28),4460) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N42
