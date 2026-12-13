import Appendix.RC40Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N40
open Cert
private def cols10_0 : List Nat := columnHints% 40 6 37
private theorem check10_0 : sample.check ((6,37),3640) entries=true := by
  apply check_from_cache sample ((6,37),3640) cols10_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_1 : List Nat := columnHints% 40 6 38
private theorem check10_1 : sample.check ((6,38),3474) entries=true := by
  apply check_from_cache sample ((6,38),3474) cols10_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_2 : List Nat := columnHints% 40 6 39
private theorem check10_2 : sample.check ((6,39),3264) entries=true := by
  apply check_from_cache sample ((6,39),3264) cols10_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_3 : List Nat := columnHints% 40 7 21
private theorem check10_3 : sample.check ((7,21),3003) entries=true := by
  apply check_from_cache sample ((7,21),3003) cols10_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_4 : List Nat := columnHints% 40 7 22
private theorem check10_4 : sample.check ((7,22),3178) entries=true := by
  apply check_from_cache sample ((7,22),3178) cols10_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_5 : List Nat := columnHints% 40 7 23
private theorem check10_5 : sample.check ((7,23),3356) entries=true := by
  apply check_from_cache sample ((7,23),3356) cols10_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_6 : List Nat := columnHints% 40 7 24
private theorem check10_6 : sample.check ((7,24),3504) entries=true := by
  apply check_from_cache sample ((7,24),3504) cols10_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_7 : List Nat := columnHints% 40 7 25
private theorem check10_7 : sample.check ((7,25),3652) entries=true := by
  apply check_from_cache sample ((7,25),3652) cols10_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_8 : List Nat := columnHints% 40 7 26
private theorem check10_8 : sample.check ((7,26),3768) entries=true := by
  apply check_from_cache sample ((7,26),3768) cols10_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_9 : List Nat := columnHints% 40 7 27
private theorem check10_9 : sample.check ((7,27),3881) entries=true := by
  apply check_from_cache sample ((7,27),3881) cols10_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_10 : List Nat := columnHints% 40 7 28
private theorem check10_10 : sample.check ((7,28),3960) entries=true := by
  apply check_from_cache sample ((7,28),3960) cols10_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_11 : List Nat := columnHints% 40 7 29
private theorem check10_11 : sample.check ((7,29),4033) entries=true := by
  apply check_from_cache sample ((7,29),4033) cols10_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block10 : group10.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,37),3640) entries && (sample.check ((6,38),3474) entries && (sample.check ((6,39),3264) entries && (sample.check ((7,21),3003) entries && (sample.check ((7,22),3178) entries && (sample.check ((7,23),3356) entries && (sample.check ((7,24),3504) entries && (sample.check ((7,25),3652) entries && (sample.check ((7,26),3768) entries && (sample.check ((7,27),3881) entries && (sample.check ((7,28),3960) entries && (sample.check ((7,29),4033) entries && (true)))))))))))))=true
  simp only [check10_0,check10_1,check10_2,check10_3,check10_4,check10_5,check10_6,check10_7,check10_8,check10_9,check10_10,check10_11,Bool.true_and]
end Shortcuts.Appendix.N40
