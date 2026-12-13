import Appendix.RC40Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N40
open Cert
private def cols8_0 : List Nat := columnHints% 40 5 32
private theorem check8_0 : sample.check ((5,32),4004) entries=true := by
  apply check_from_cache sample ((5,32),4004) cols8_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_1 : List Nat := columnHints% 40 5 33
private theorem check8_1 : sample.check ((5,33),3981) entries=true := by
  apply check_from_cache sample ((5,33),3981) cols8_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_2 : List Nat := columnHints% 40 5 34
private theorem check8_2 : sample.check ((5,34),3920) entries=true := by
  apply check_from_cache sample ((5,34),3920) cols8_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_3 : List Nat := columnHints% 40 5 35
private theorem check8_3 : sample.check ((5,35),3845) entries=true := by
  apply check_from_cache sample ((5,35),3845) cols8_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_4 : List Nat := columnHints% 40 5 36
private theorem check8_4 : sample.check ((5,36),3730) entries=true := by
  apply check_from_cache sample ((5,36),3730) cols8_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_5 : List Nat := columnHints% 40 5 37
private theorem check8_5 : sample.check ((5,37),3598) entries=true := by
  apply check_from_cache sample ((5,37),3598) cols8_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_6 : List Nat := columnHints% 40 5 38
private theorem check8_6 : sample.check ((5,38),3424) entries=true := by
  apply check_from_cache sample ((5,38),3424) cols8_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_7 : List Nat := columnHints% 40 5 39
private theorem check8_7 : sample.check ((5,39),3230) entries=true := by
  apply check_from_cache sample ((5,39),3230) cols8_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_8 : List Nat := columnHints% 40 6 21
private theorem check8_8 : sample.check ((6,21),3024) entries=true := by
  apply check_from_cache sample ((6,21),3024) cols8_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_9 : List Nat := columnHints% 40 6 22
private theorem check8_9 : sample.check ((6,22),3206) entries=true := by
  apply check_from_cache sample ((6,22),3206) cols8_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_10 : List Nat := columnHints% 40 6 23
private theorem check8_10 : sample.check ((6,23),3360) entries=true := by
  apply check_from_cache sample ((6,23),3360) cols8_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_11 : List Nat := columnHints% 40 6 24
private theorem check8_11 : sample.check ((6,24),3516) entries=true := by
  apply check_from_cache sample ((6,24),3516) cols8_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,32),4004) entries && (sample.check ((5,33),3981) entries && (sample.check ((5,34),3920) entries && (sample.check ((5,35),3845) entries && (sample.check ((5,36),3730) entries && (sample.check ((5,37),3598) entries && (sample.check ((5,38),3424) entries && (sample.check ((5,39),3230) entries && (sample.check ((6,21),3024) entries && (sample.check ((6,22),3206) entries && (sample.check ((6,23),3360) entries && (sample.check ((6,24),3516) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N40
