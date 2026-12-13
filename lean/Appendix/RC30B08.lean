import Appendix.RC30Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N30
open Cert
private def cols8_0 : List Nat := columnHints% 30 5 27
private theorem check8_0 : sample.check ((5,27),1563) entries=true := by
  apply check_from_cache sample ((5,27),1563) cols8_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_1 : List Nat := columnHints% 30 5 28
private theorem check8_1 : sample.check ((5,28),1474) entries=true := by
  apply check_from_cache sample ((5,28),1474) cols8_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_2 : List Nat := columnHints% 30 5 29
private theorem check8_2 : sample.check ((5,29),1370) entries=true := by
  apply check_from_cache sample ((5,29),1370) cols8_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_3 : List Nat := columnHints% 30 6 14
private theorem check8_3 : sample.check ((6,14),996) entries=true := by
  apply check_from_cache sample ((6,14),996) cols8_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_4 : List Nat := columnHints% 30 6 15
private theorem check8_4 : sample.check ((6,15),1112) entries=true := by
  apply check_from_cache sample ((6,15),1112) cols8_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_5 : List Nat := columnHints% 30 6 16
private theorem check8_5 : sample.check ((6,16),1232) entries=true := by
  apply check_from_cache sample ((6,16),1232) cols8_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_6 : List Nat := columnHints% 30 6 17
private theorem check8_6 : sample.check ((6,17),1330) entries=true := by
  apply check_from_cache sample ((6,17),1330) cols8_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_7 : List Nat := columnHints% 30 6 18
private theorem check8_7 : sample.check ((6,18),1429) entries=true := by
  apply check_from_cache sample ((6,18),1429) cols8_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_8 : List Nat := columnHints% 30 6 19
private theorem check8_8 : sample.check ((6,19),1504) entries=true := by
  apply check_from_cache sample ((6,19),1504) cols8_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_9 : List Nat := columnHints% 30 6 20
private theorem check8_9 : sample.check ((6,20),1577) entries=true := by
  apply check_from_cache sample ((6,20),1577) cols8_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_10 : List Nat := columnHints% 30 6 21
private theorem check8_10 : sample.check ((6,21),1624) entries=true := by
  apply check_from_cache sample ((6,21),1624) cols8_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_11 : List Nat := columnHints% 30 6 22
private theorem check8_11 : sample.check ((6,22),1666) entries=true := by
  apply check_from_cache sample ((6,22),1666) cols8_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,27),1563) entries && (sample.check ((5,28),1474) entries && (sample.check ((5,29),1370) entries && (sample.check ((6,14),996) entries && (sample.check ((6,15),1112) entries && (sample.check ((6,16),1232) entries && (sample.check ((6,17),1330) entries && (sample.check ((6,18),1429) entries && (sample.check ((6,19),1504) entries && (sample.check ((6,20),1577) entries && (sample.check ((6,21),1624) entries && (sample.check ((6,22),1666) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N30
