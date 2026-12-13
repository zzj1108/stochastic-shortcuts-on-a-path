import Appendix.RC24Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N24
open Cert
private def cols8_0 : List Nat := columnHints% 24 6 22
private theorem check8_0 : sample.check ((6,22),742) entries=true := by
  apply check_from_cache sample ((6,22),742) cols8_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_1 : List Nat := columnHints% 24 6 23
private theorem check8_1 : sample.check ((6,23),672) entries=true := by
  apply check_from_cache sample ((6,23),672) cols8_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_2 : List Nat := columnHints% 24 7 12
private theorem check8_2 : sample.check ((7,12),424) entries=true := by
  apply check_from_cache sample ((7,12),424) cols8_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_3 : List Nat := columnHints% 24 7 13
private theorem check8_3 : sample.check ((7,13),517) entries=true := by
  apply check_from_cache sample ((7,13),517) cols8_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_4 : List Nat := columnHints% 24 7 14
private theorem check8_4 : sample.check ((7,14),590) entries=true := by
  apply check_from_cache sample ((7,14),590) cols8_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_5 : List Nat := columnHints% 24 7 15
private theorem check8_5 : sample.check ((7,15),662) entries=true := by
  apply check_from_cache sample ((7,15),662) cols8_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_6 : List Nat := columnHints% 24 7 16
private theorem check8_6 : sample.check ((7,16),712) entries=true := by
  apply check_from_cache sample ((7,16),712) cols8_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_7 : List Nat := columnHints% 24 7 17
private theorem check8_7 : sample.check ((7,17),758) entries=true := by
  apply check_from_cache sample ((7,17),758) cols8_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_8 : List Nat := columnHints% 24 7 18
private theorem check8_8 : sample.check ((7,18),780) entries=true := by
  apply check_from_cache sample ((7,18),780) cols8_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_9 : List Nat := columnHints% 24 7 19
private theorem check8_9 : sample.check ((7,19),795) entries=true := by
  apply check_from_cache sample ((7,19),795) cols8_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_10 : List Nat := columnHints% 24 7 20
private theorem check8_10 : sample.check ((7,20),784) entries=true := by
  apply check_from_cache sample ((7,20),784) cols8_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_11 : List Nat := columnHints% 24 7 21
private theorem check8_11 : sample.check ((7,21),763) entries=true := by
  apply check_from_cache sample ((7,21),763) cols8_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,22),742) entries && (sample.check ((6,23),672) entries && (sample.check ((7,12),424) entries && (sample.check ((7,13),517) entries && (sample.check ((7,14),590) entries && (sample.check ((7,15),662) entries && (sample.check ((7,16),712) entries && (sample.check ((7,17),758) entries && (sample.check ((7,18),780) entries && (sample.check ((7,19),795) entries && (sample.check ((7,20),784) entries && (sample.check ((7,21),763) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N24
