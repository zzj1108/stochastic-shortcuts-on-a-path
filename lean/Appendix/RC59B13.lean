import Appendix.RC59Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N59
open Cert
private theorem check13_0 : sample.check ((12,36),11618) entries=true := by decide +kernel
private def cols13_1 : List Nat := columnHints% 59 12 37
private theorem check13_1 : sample.check ((12,37),11924) entries=true := by
  apply check_from_cache sample ((12,37),11924) cols13_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_2 : List Nat := columnHints% 59 12 38
private theorem check13_2 : sample.check ((12,38),12227) entries=true := by
  apply check_from_cache sample ((12,38),12227) cols13_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_3 : List Nat := columnHints% 59 12 39
private theorem check13_3 : sample.check ((12,39),12480) entries=true := by
  apply check_from_cache sample ((12,39),12480) cols13_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_4 : List Nat := columnHints% 59 12 40
private theorem check13_4 : sample.check ((12,40),12727) entries=true := by
  apply check_from_cache sample ((12,40),12727) cols13_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_5 : List Nat := columnHints% 59 12 41
private theorem check13_5 : sample.check ((12,41),12922) entries=true := by
  apply check_from_cache sample ((12,41),12922) cols13_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_6 : List Nat := columnHints% 59 12 42
private theorem check13_6 : sample.check ((12,42),13108) entries=true := by
  apply check_from_cache sample ((12,42),13108) cols13_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_7 : List Nat := columnHints% 59 12 43
private theorem check13_7 : sample.check ((12,43),13240) entries=true := by
  apply check_from_cache sample ((12,43),13240) cols13_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_8 : List Nat := columnHints% 59 12 44
private theorem check13_8 : sample.check ((12,44),13360) entries=true := by
  apply check_from_cache sample ((12,44),13360) cols13_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_9 : List Nat := columnHints% 59 12 45
private theorem check13_9 : sample.check ((12,45),13424) entries=true := by
  apply check_from_cache sample ((12,45),13424) cols13_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_10 : List Nat := columnHints% 59 12 46
private theorem check13_10 : sample.check ((12,46),13473) entries=true := by
  apply check_from_cache sample ((12,46),13473) cols13_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols13_11 : List Nat := columnHints% 59 12 47
private theorem check13_11 : sample.check ((12,47),13464) entries=true := by
  apply check_from_cache sample ((12,47),13464) cols13_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block13 : group13.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,36),11618) entries && (sample.check ((12,37),11924) entries && (sample.check ((12,38),12227) entries && (sample.check ((12,39),12480) entries && (sample.check ((12,40),12727) entries && (sample.check ((12,41),12922) entries && (sample.check ((12,42),13108) entries && (sample.check ((12,43),13240) entries && (sample.check ((12,44),13360) entries && (sample.check ((12,45),13424) entries && (sample.check ((12,46),13473) entries && (sample.check ((12,47),13464) entries && (true)))))))))))))=true
  simp only [check13_0,check13_1,check13_2,check13_3,check13_4,check13_5,check13_6,check13_7,check13_8,check13_9,check13_10,check13_11,Bool.true_and]
end Shortcuts.Appendix.N59
