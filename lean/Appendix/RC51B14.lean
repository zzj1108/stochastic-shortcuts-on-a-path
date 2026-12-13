import Appendix.RC51Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N51
open Cert
private def cols14_0 : List Nat := columnHints% 51 12 35
private theorem check14_0 : sample.check ((12,35),8096) entries=true := by
  apply check_from_cache sample ((12,35),8096) cols14_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_1 : List Nat := columnHints% 51 12 36
private theorem check14_1 : sample.check ((12,36),8258) entries=true := by
  apply check_from_cache sample ((12,36),8258) cols14_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_2 : List Nat := columnHints% 51 12 37
private theorem check14_2 : sample.check ((12,37),8372) entries=true := by
  apply check_from_cache sample ((12,37),8372) cols14_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_3 : List Nat := columnHints% 51 12 38
private theorem check14_3 : sample.check ((12,38),8475) entries=true := by
  apply check_from_cache sample ((12,38),8475) cols14_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_4 : List Nat := columnHints% 51 12 39
private theorem check14_4 : sample.check ((12,39),8528) entries=true := by
  apply check_from_cache sample ((12,39),8528) cols14_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_5 : List Nat := columnHints% 51 12 40
private theorem check14_5 : sample.check ((12,40),8567) entries=true := by
  apply check_from_cache sample ((12,40),8567) cols14_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_6 : List Nat := columnHints% 51 12 41
private theorem check14_6 : sample.check ((12,41),8554) entries=true := by
  apply check_from_cache sample ((12,41),8554) cols14_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_7 : List Nat := columnHints% 51 12 42
private theorem check14_7 : sample.check ((12,42),8524) entries=true := by
  apply check_from_cache sample ((12,42),8524) cols14_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_8 : List Nat := columnHints% 51 12 43
private theorem check14_8 : sample.check ((12,43),8440) entries=true := by
  apply check_from_cache sample ((12,43),8440) cols14_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_9 : List Nat := columnHints% 51 12 44
private theorem check14_9 : sample.check ((12,44),8336) entries=true := by
  apply check_from_cache sample ((12,44),8336) cols14_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_10 : List Nat := columnHints% 51 12 45
private theorem check14_10 : sample.check ((12,45),8176) entries=true := by
  apply check_from_cache sample ((12,45),8176) cols14_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_11 : List Nat := columnHints% 51 12 46
private theorem check14_11 : sample.check ((12,46),7993) entries=true := by
  apply check_from_cache sample ((12,46),7993) cols14_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block14 : group14.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,35),8096) entries && (sample.check ((12,36),8258) entries && (sample.check ((12,37),8372) entries && (sample.check ((12,38),8475) entries && (sample.check ((12,39),8528) entries && (sample.check ((12,40),8567) entries && (sample.check ((12,41),8554) entries && (sample.check ((12,42),8524) entries && (sample.check ((12,43),8440) entries && (sample.check ((12,44),8336) entries && (sample.check ((12,45),8176) entries && (sample.check ((12,46),7993) entries && (true)))))))))))))=true
  simp only [check14_0,check14_1,check14_2,check14_3,check14_4,check14_5,check14_6,check14_7,check14_8,check14_9,check14_10,check14_11,Bool.true_and]
end Shortcuts.Appendix.N51
