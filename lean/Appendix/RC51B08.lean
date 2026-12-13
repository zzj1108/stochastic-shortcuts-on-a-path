import Appendix.RC51Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N51
open Cert
private def cols8_0 : List Nat := columnHints% 51 8 35
private theorem check8_0 : sample.check ((8,35),8216) entries=true := by
  apply check_from_cache sample ((8,35),8216) cols8_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_1 : List Nat := columnHints% 51 8 36
private theorem check8_1 : sample.check ((8,36),8351) entries=true := by
  apply check_from_cache sample ((8,36),8351) cols8_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_2 : List Nat := columnHints% 51 8 37
private theorem check8_2 : sample.check ((8,37),8442) entries=true := by
  apply check_from_cache sample ((8,37),8442) cols8_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_3 : List Nat := columnHints% 51 8 38
private theorem check8_3 : sample.check ((8,38),8524) entries=true := by
  apply check_from_cache sample ((8,38),8524) cols8_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_4 : List Nat := columnHints% 51 8 39
private theorem check8_4 : sample.check ((8,39),8560) entries=true := by
  apply check_from_cache sample ((8,39),8560) cols8_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_5 : List Nat := columnHints% 51 8 40
private theorem check8_5 : sample.check ((8,40),8584) entries=true := by
  apply check_from_cache sample ((8,40),8584) cols8_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_6 : List Nat := columnHints% 51 8 41
private theorem check8_6 : sample.check ((8,41),8560) entries=true := by
  apply check_from_cache sample ((8,41),8560) cols8_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_7 : List Nat := columnHints% 51 8 42
private theorem check8_7 : sample.check ((8,42),8521) entries=true := by
  apply check_from_cache sample ((8,42),8521) cols8_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_8 : List Nat := columnHints% 51 8 43
private theorem check8_8 : sample.check ((8,43),8432) entries=true := by
  apply check_from_cache sample ((8,43),8432) cols8_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_9 : List Nat := columnHints% 51 8 44
private theorem check8_9 : sample.check ((8,44),8325) entries=true := by
  apply check_from_cache sample ((8,44),8325) cols8_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_10 : List Nat := columnHints% 51 8 45
private theorem check8_10 : sample.check ((8,45),8166) entries=true := by
  apply check_from_cache sample ((8,45),8166) cols8_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_11 : List Nat := columnHints% 51 8 46
private theorem check8_11 : sample.check ((8,46),7986) entries=true := by
  apply check_from_cache sample ((8,46),7986) cols8_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,35),8216) entries && (sample.check ((8,36),8351) entries && (sample.check ((8,37),8442) entries && (sample.check ((8,38),8524) entries && (sample.check ((8,39),8560) entries && (sample.check ((8,40),8584) entries && (sample.check ((8,41),8560) entries && (sample.check ((8,42),8521) entries && (sample.check ((8,43),8432) entries && (sample.check ((8,44),8325) entries && (sample.check ((8,45),8166) entries && (sample.check ((8,46),7986) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N51
