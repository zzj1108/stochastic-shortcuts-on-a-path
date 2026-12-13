import Appendix.RC59Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N59
open Cert
private def cols19_0 : List Nat := columnHints% 59 15 52
private theorem check19_0 : sample.check ((15,52),12702) entries=true := by
  apply check_from_cache sample ((15,52),12702) cols19_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_1 : List Nat := columnHints% 59 15 53
private theorem check19_1 : sample.check ((15,53),12465) entries=true := by
  apply check_from_cache sample ((15,53),12465) cols19_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_2 : List Nat := columnHints% 59 15 54
private theorem check19_2 : sample.check ((15,54),12160) entries=true := by
  apply check_from_cache sample ((15,54),12160) cols19_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check19_3 : sample.check ((15,55),11825) entries=true := by decide +kernel
private theorem check19_4 : sample.check ((16,39),11880) entries=true := by decide +kernel
private def cols19_5 : List Nat := columnHints% 59 16 40
private theorem check19_5 : sample.check ((16,40),12170) entries=true := by
  apply check_from_cache sample ((16,40),12170) cols19_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_6 : List Nat := columnHints% 59 16 41
private theorem check19_6 : sample.check ((16,41),12404) entries=true := by
  apply check_from_cache sample ((16,41),12404) cols19_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_7 : List Nat := columnHints% 59 16 42
private theorem check19_7 : sample.check ((16,42),12627) entries=true := by
  apply check_from_cache sample ((16,42),12627) cols19_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_8 : List Nat := columnHints% 59 16 43
private theorem check19_8 : sample.check ((16,43),12792) entries=true := by
  apply check_from_cache sample ((16,43),12792) cols19_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_9 : List Nat := columnHints% 59 16 44
private theorem check19_9 : sample.check ((16,44),12943) entries=true := by
  apply check_from_cache sample ((16,44),12943) cols19_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_10 : List Nat := columnHints% 59 16 45
private theorem check19_10 : sample.check ((16,45),13034) entries=true := by
  apply check_from_cache sample ((16,45),13034) cols19_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols19_11 : List Nat := columnHints% 59 16 46
private theorem check19_11 : sample.check ((16,46),13108) entries=true := by
  apply check_from_cache sample ((16,46),13108) cols19_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block19 : group19.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((15,52),12702) entries && (sample.check ((15,53),12465) entries && (sample.check ((15,54),12160) entries && (sample.check ((15,55),11825) entries && (sample.check ((16,39),11880) entries && (sample.check ((16,40),12170) entries && (sample.check ((16,41),12404) entries && (sample.check ((16,42),12627) entries && (sample.check ((16,43),12792) entries && (sample.check ((16,44),12943) entries && (sample.check ((16,45),13034) entries && (sample.check ((16,46),13108) entries && (true)))))))))))))=true
  simp only [check19_0,check19_1,check19_2,check19_3,check19_4,check19_5,check19_6,check19_7,check19_8,check19_9,check19_10,check19_11,Bool.true_and]
end Shortcuts.Appendix.N59
