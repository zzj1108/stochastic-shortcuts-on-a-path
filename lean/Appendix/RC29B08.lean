import Appendix.RC29Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N29
open Cert
private def cols8_0 : List Nat := columnHints% 29 6 27
private theorem check8_0 : sample.check ((6,27),1330) entries=true := by
  apply check_from_cache sample ((6,27),1330) cols8_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_1 : List Nat := columnHints% 29 6 28
private theorem check8_1 : sample.check ((6,28),1232) entries=true := by
  apply check_from_cache sample ((6,28),1232) cols8_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check8_2 : sample.check ((7,15),987) entries=true := by decide +kernel
private def cols8_3 : List Nat := columnHints% 29 7 16
private theorem check8_3 : sample.check ((7,16),1092) entries=true := by
  apply check_from_cache sample ((7,16),1092) cols8_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_4 : List Nat := columnHints% 29 7 17
private theorem check8_4 : sample.check ((7,17),1198) entries=true := by
  apply check_from_cache sample ((7,17),1198) cols8_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_5 : List Nat := columnHints% 29 7 18
private theorem check8_5 : sample.check ((7,18),1280) entries=true := by
  apply check_from_cache sample ((7,18),1280) cols8_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_6 : List Nat := columnHints% 29 7 19
private theorem check8_6 : sample.check ((7,19),1360) entries=true := by
  apply check_from_cache sample ((7,19),1360) cols8_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_7 : List Nat := columnHints% 29 7 20
private theorem check8_7 : sample.check ((7,20),1414) entries=true := by
  apply check_from_cache sample ((7,20),1414) cols8_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_8 : List Nat := columnHints% 29 7 21
private theorem check8_8 : sample.check ((7,21),1463) entries=true := by
  apply check_from_cache sample ((7,21),1463) cols8_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_9 : List Nat := columnHints% 29 7 22
private theorem check8_9 : sample.check ((7,22),1484) entries=true := by
  apply check_from_cache sample ((7,22),1484) cols8_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_10 : List Nat := columnHints% 29 7 23
private theorem check8_10 : sample.check ((7,23),1497) entries=true := by
  apply check_from_cache sample ((7,23),1497) cols8_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_11 : List Nat := columnHints% 29 7 24
private theorem check8_11 : sample.check ((7,24),1480) entries=true := by
  apply check_from_cache sample ((7,24),1480) cols8_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,27),1330) entries && (sample.check ((6,28),1232) entries && (sample.check ((7,15),987) entries && (sample.check ((7,16),1092) entries && (sample.check ((7,17),1198) entries && (sample.check ((7,18),1280) entries && (sample.check ((7,19),1360) entries && (sample.check ((7,20),1414) entries && (sample.check ((7,21),1463) entries && (sample.check ((7,22),1484) entries && (sample.check ((7,23),1497) entries && (sample.check ((7,24),1480) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N29
