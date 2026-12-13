import Appendix.RC51Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N51
open Cert
private def cols18_0 : List Nat := columnHints% 51 15 35
private theorem check18_0 : sample.check ((15,35),7660) entries=true := by
  apply check_from_cache sample ((15,35),7660) cols18_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_1 : List Nat := columnHints% 51 15 36
private theorem check18_1 : sample.check ((15,36),7830) entries=true := by
  apply check_from_cache sample ((15,36),7830) cols18_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_2 : List Nat := columnHints% 51 15 37
private theorem check18_2 : sample.check ((15,37),7989) entries=true := by
  apply check_from_cache sample ((15,37),7989) cols18_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_3 : List Nat := columnHints% 51 15 38
private theorem check18_3 : sample.check ((15,38),8096) entries=true := by
  apply check_from_cache sample ((15,38),8096) cols18_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_4 : List Nat := columnHints% 51 15 39
private theorem check18_4 : sample.check ((15,39),8189) entries=true := by
  apply check_from_cache sample ((15,39),8189) cols18_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_5 : List Nat := columnHints% 51 15 40
private theorem check18_5 : sample.check ((15,40),8228) entries=true := by
  apply check_from_cache sample ((15,40),8228) cols18_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_6 : List Nat := columnHints% 51 15 41
private theorem check18_6 : sample.check ((15,41),8250) entries=true := by
  apply check_from_cache sample ((15,41),8250) cols18_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_7 : List Nat := columnHints% 51 15 42
private theorem check18_7 : sample.check ((15,42),8216) entries=true := by
  apply check_from_cache sample ((15,42),8216) cols18_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_8 : List Nat := columnHints% 51 15 43
private theorem check18_8 : sample.check ((15,43),8162) entries=true := by
  apply check_from_cache sample ((15,43),8162) cols18_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_9 : List Nat := columnHints% 51 15 44
private theorem check18_9 : sample.check ((15,44),8050) entries=true := by
  apply check_from_cache sample ((15,44),8050) cols18_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_10 : List Nat := columnHints% 51 15 45
private theorem check18_10 : sample.check ((15,45),7915) entries=true := by
  apply check_from_cache sample ((15,45),7915) cols18_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check18_11 : sample.check ((15,46),7720) entries=true := by decide +kernel
theorem block18 : group18.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((15,35),7660) entries && (sample.check ((15,36),7830) entries && (sample.check ((15,37),7989) entries && (sample.check ((15,38),8096) entries && (sample.check ((15,39),8189) entries && (sample.check ((15,40),8228) entries && (sample.check ((15,41),8250) entries && (sample.check ((15,42),8216) entries && (sample.check ((15,43),8162) entries && (sample.check ((15,44),8050) entries && (sample.check ((15,45),7915) entries && (sample.check ((15,46),7720) entries && (true)))))))))))))=true
  simp only [check18_0,check18_1,check18_2,check18_3,check18_4,check18_5,check18_6,check18_7,check18_8,check18_9,check18_10,check18_11,Bool.true_and]
end Shortcuts.Appendix.N51
