import Appendix.RC50Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N50
open Cert
private def cols8_0 : List Nat := columnHints% 50 6 40
private theorem check8_0 : sample.check ((6,40),7902) entries=true := by
  apply check_from_cache sample ((6,40),7902) cols8_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_1 : List Nat := columnHints% 50 6 41
private theorem check8_1 : sample.check ((6,41),7854) entries=true := by
  apply check_from_cache sample ((6,41),7854) cols8_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_2 : List Nat := columnHints% 50 6 42
private theorem check8_2 : sample.check ((6,42),7791) entries=true := by
  apply check_from_cache sample ((6,42),7791) cols8_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_3 : List Nat := columnHints% 50 6 43
private theorem check8_3 : sample.check ((6,43),7680) entries=true := by
  apply check_from_cache sample ((6,43),7680) cols8_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_4 : List Nat := columnHints% 50 6 44
private theorem check8_4 : sample.check ((6,44),7551) entries=true := by
  apply check_from_cache sample ((6,44),7551) cols8_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_5 : List Nat := columnHints% 50 6 45
private theorem check8_5 : sample.check ((6,45),7372) entries=true := by
  apply check_from_cache sample ((6,45),7372) cols8_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_6 : List Nat := columnHints% 50 6 46
private theorem check8_6 : sample.check ((6,46),7172) entries=true := by
  apply check_from_cache sample ((6,46),7172) cols8_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_7 : List Nat := columnHints% 50 6 47
private theorem check8_7 : sample.check ((6,47),6920) entries=true := by
  apply check_from_cache sample ((6,47),6920) cols8_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_8 : List Nat := columnHints% 50 6 48
private theorem check8_8 : sample.check ((6,48),6644) entries=true := by
  apply check_from_cache sample ((6,48),6644) cols8_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_9 : List Nat := columnHints% 50 7 28
private theorem check8_9 : sample.check ((7,28),6460) entries=true := by
  apply check_from_cache sample ((7,28),6460) cols8_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_10 : List Nat := columnHints% 50 7 29
private theorem check8_10 : sample.check ((7,29),6713) entries=true := by
  apply check_from_cache sample ((7,29),6713) cols8_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_11 : List Nat := columnHints% 50 7 30
private theorem check8_11 : sample.check ((7,30),6930) entries=true := by
  apply check_from_cache sample ((7,30),6930) cols8_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,40),7902) entries && (sample.check ((6,41),7854) entries && (sample.check ((6,42),7791) entries && (sample.check ((6,43),7680) entries && (sample.check ((6,44),7551) entries && (sample.check ((6,45),7372) entries && (sample.check ((6,46),7172) entries && (sample.check ((6,47),6920) entries && (sample.check ((6,48),6644) entries && (sample.check ((7,28),6460) entries && (sample.check ((7,29),6713) entries && (sample.check ((7,30),6930) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N50
