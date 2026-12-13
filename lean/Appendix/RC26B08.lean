import Appendix.RC26Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N26
open Cert
private def cols8_0 : List Nat := columnHints% 26 6 24
private theorem check8_0 : sample.check ((6,24),954) entries=true := by
  apply check_from_cache sample ((6,24),954) cols8_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_1 : List Nat := columnHints% 26 6 25
private theorem check8_1 : sample.check ((6,25),870) entries=true := by
  apply check_from_cache sample ((6,25),870) cols8_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check8_2 : sample.check ((7,13),605) entries=true := by decide +kernel
private def cols8_3 : List Nat := columnHints% 26 7 14
private theorem check8_3 : sample.check ((7,14),698) entries=true := by
  apply check_from_cache sample ((7,14),698) cols8_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_4 : List Nat := columnHints% 26 7 15
private theorem check8_4 : sample.check ((7,15),792) entries=true := by
  apply check_from_cache sample ((7,15),792) cols8_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_5 : List Nat := columnHints% 26 7 16
private theorem check8_5 : sample.check ((7,16),864) entries=true := by
  apply check_from_cache sample ((7,16),864) cols8_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_6 : List Nat := columnHints% 26 7 17
private theorem check8_6 : sample.check ((7,17),934) entries=true := by
  apply check_from_cache sample ((7,17),934) cols8_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_7 : List Nat := columnHints% 26 7 18
private theorem check8_7 : sample.check ((7,18),980) entries=true := by
  apply check_from_cache sample ((7,18),980) cols8_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_8 : List Nat := columnHints% 26 7 19
private theorem check8_8 : sample.check ((7,19),1021) entries=true := by
  apply check_from_cache sample ((7,19),1021) cols8_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_9 : List Nat := columnHints% 26 7 20
private theorem check8_9 : sample.check ((7,20),1036) entries=true := by
  apply check_from_cache sample ((7,20),1036) cols8_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_10 : List Nat := columnHints% 26 7 21
private theorem check8_10 : sample.check ((7,21),1043) entries=true := by
  apply check_from_cache sample ((7,21),1043) cols8_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_11 : List Nat := columnHints% 26 7 22
private theorem check8_11 : sample.check ((7,22),1022) entries=true := by
  apply check_from_cache sample ((7,22),1022) cols8_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,24),954) entries && (sample.check ((6,25),870) entries && (sample.check ((7,13),605) entries && (sample.check ((7,14),698) entries && (sample.check ((7,15),792) entries && (sample.check ((7,16),864) entries && (sample.check ((7,17),934) entries && (sample.check ((7,18),980) entries && (sample.check ((7,19),1021) entries && (sample.check ((7,20),1036) entries && (sample.check ((7,21),1043) entries && (sample.check ((7,22),1022) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N26
