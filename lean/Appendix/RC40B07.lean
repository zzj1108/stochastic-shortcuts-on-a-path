import Appendix.RC40Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N40
open Cert
private def cols7_0 : List Nat := columnHints% 40 4 39
private theorem check7_0 : sample.check ((4,39),3162) entries=true := by
  apply check_from_cache sample ((4,39),3162) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 40 5 21
private theorem check7_1 : sample.check ((5,21),3026) entries=true := by
  apply check_from_cache sample ((5,21),3026) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 40 5 22
private theorem check7_2 : sample.check ((5,22),3184) entries=true := by
  apply check_from_cache sample ((5,22),3184) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 40 5 23
private theorem check7_3 : sample.check ((5,23),3346) entries=true := by
  apply check_from_cache sample ((5,23),3346) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 40 5 24
private theorem check7_4 : sample.check ((5,24),3480) entries=true := by
  apply check_from_cache sample ((5,24),3480) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 40 5 25
private theorem check7_5 : sample.check ((5,25),3615) entries=true := by
  apply check_from_cache sample ((5,25),3615) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_6 : List Nat := columnHints% 40 5 26
private theorem check7_6 : sample.check ((5,26),3720) entries=true := by
  apply check_from_cache sample ((5,26),3720) cols7_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_7 : List Nat := columnHints% 40 5 27
private theorem check7_7 : sample.check ((5,27),3823) entries=true := by
  apply check_from_cache sample ((5,27),3823) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 40 5 28
private theorem check7_8 : sample.check ((5,28),3894) entries=true := by
  apply check_from_cache sample ((5,28),3894) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 40 5 29
private theorem check7_9 : sample.check ((5,29),3960) entries=true := by
  apply check_from_cache sample ((5,29),3960) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 40 5 30
private theorem check7_10 : sample.check ((5,30),3992) entries=true := by
  apply check_from_cache sample ((5,30),3992) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 40 5 31
private theorem check7_11 : sample.check ((5,31),4016) entries=true := by
  apply check_from_cache sample ((5,31),4016) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,39),3162) entries && (sample.check ((5,21),3026) entries && (sample.check ((5,22),3184) entries && (sample.check ((5,23),3346) entries && (sample.check ((5,24),3480) entries && (sample.check ((5,25),3615) entries && (sample.check ((5,26),3720) entries && (sample.check ((5,27),3823) entries && (sample.check ((5,28),3894) entries && (sample.check ((5,29),3960) entries && (sample.check ((5,30),3992) entries && (sample.check ((5,31),4016) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N40
