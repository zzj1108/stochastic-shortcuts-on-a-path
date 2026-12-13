import Appendix.RC44Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N44
open Cert
private def cols8_0 : List Nat := columnHints% 44 5 40
private theorem check8_0 : sample.check ((5,40),4896) entries=true := by
  apply check_from_cache sample ((5,40),4896) cols8_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_1 : List Nat := columnHints% 44 5 41
private theorem check8_1 : sample.check ((5,41),4727) entries=true := by
  apply check_from_cache sample ((5,41),4727) cols8_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_2 : List Nat := columnHints% 44 5 42
private theorem check8_2 : sample.check ((5,42),4512) entries=true := by
  apply check_from_cache sample ((5,42),4512) cols8_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_3 : List Nat := columnHints% 44 5 43
private theorem check8_3 : sample.check ((5,43),4275) entries=true := by
  apply check_from_cache sample ((5,43),4275) cols8_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_4 : List Nat := columnHints% 44 6 24
private theorem check8_4 : sample.check ((6,24),4248) entries=true := by
  apply check_from_cache sample ((6,24),4248) cols8_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_5 : List Nat := columnHints% 44 6 25
private theorem check8_5 : sample.check ((6,25),4434) entries=true := by
  apply check_from_cache sample ((6,25),4434) cols8_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_6 : List Nat := columnHints% 44 6 26
private theorem check8_6 : sample.check ((6,26),4623) entries=true := by
  apply check_from_cache sample ((6,26),4623) cols8_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_7 : List Nat := columnHints% 44 6 27
private theorem check8_7 : sample.check ((6,27),4780) entries=true := by
  apply check_from_cache sample ((6,27),4780) cols8_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_8 : List Nat := columnHints% 44 6 28
private theorem check8_8 : sample.check ((6,28),4937) entries=true := by
  apply check_from_cache sample ((6,28),4937) cols8_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_9 : List Nat := columnHints% 44 6 29
private theorem check8_9 : sample.check ((6,29),5060) entries=true := by
  apply check_from_cache sample ((6,29),5060) cols8_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_10 : List Nat := columnHints% 44 6 30
private theorem check8_10 : sample.check ((6,30),5180) entries=true := by
  apply check_from_cache sample ((6,30),5180) cols8_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_11 : List Nat := columnHints% 44 6 31
private theorem check8_11 : sample.check ((6,31),5264) entries=true := by
  apply check_from_cache sample ((6,31),5264) cols8_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,40),4896) entries && (sample.check ((5,41),4727) entries && (sample.check ((5,42),4512) entries && (sample.check ((5,43),4275) entries && (sample.check ((6,24),4248) entries && (sample.check ((6,25),4434) entries && (sample.check ((6,26),4623) entries && (sample.check ((6,27),4780) entries && (sample.check ((6,28),4937) entries && (sample.check ((6,29),5060) entries && (sample.check ((6,30),5180) entries && (sample.check ((6,31),5264) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N44
