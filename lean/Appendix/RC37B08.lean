import Appendix.RC37Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N37
open Cert
private def cols8_0 : List Nat := columnHints% 37 6 33
private theorem check8_0 : sample.check ((6,33),3016) entries=true := by
  apply check_from_cache sample ((6,33),3016) cols8_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_1 : List Nat := columnHints% 37 6 34
private theorem check8_1 : sample.check ((6,34),2907) entries=true := by
  apply check_from_cache sample ((6,34),2907) cols8_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_2 : List Nat := columnHints% 37 6 35
private theorem check8_2 : sample.check ((6,35),2758) entries=true := by
  apply check_from_cache sample ((6,35),2758) cols8_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_3 : List Nat := columnHints% 37 6 36
private theorem check8_3 : sample.check ((6,36),2590) entries=true := by
  apply check_from_cache sample ((6,36),2590) cols8_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_4 : List Nat := columnHints% 37 7 21
private theorem check8_4 : sample.check ((7,21),2583) entries=true := by
  apply check_from_cache sample ((7,21),2583) cols8_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_5 : List Nat := columnHints% 37 7 22
private theorem check8_5 : sample.check ((7,22),2716) entries=true := by
  apply check_from_cache sample ((7,22),2716) cols8_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_6 : List Nat := columnHints% 37 7 23
private theorem check8_6 : sample.check ((7,23),2849) entries=true := by
  apply check_from_cache sample ((7,23),2849) cols8_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_7 : List Nat := columnHints% 37 7 24
private theorem check8_7 : sample.check ((7,24),2952) entries=true := by
  apply check_from_cache sample ((7,24),2952) cols8_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_8 : List Nat := columnHints% 37 7 25
private theorem check8_8 : sample.check ((7,25),3052) entries=true := by
  apply check_from_cache sample ((7,25),3052) cols8_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_9 : List Nat := columnHints% 37 7 26
private theorem check8_9 : sample.check ((7,26),3120) entries=true := by
  apply check_from_cache sample ((7,26),3120) cols8_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_10 : List Nat := columnHints% 37 7 27
private theorem check8_10 : sample.check ((7,27),3182) entries=true := by
  apply check_from_cache sample ((7,27),3182) cols8_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_11 : List Nat := columnHints% 37 7 28
private theorem check8_11 : sample.check ((7,28),3210) entries=true := by
  apply check_from_cache sample ((7,28),3210) cols8_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,33),3016) entries && (sample.check ((6,34),2907) entries && (sample.check ((6,35),2758) entries && (sample.check ((6,36),2590) entries && (sample.check ((7,21),2583) entries && (sample.check ((7,22),2716) entries && (sample.check ((7,23),2849) entries && (sample.check ((7,24),2952) entries && (sample.check ((7,25),3052) entries && (sample.check ((7,26),3120) entries && (sample.check ((7,27),3182) entries && (sample.check ((7,28),3210) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N37
