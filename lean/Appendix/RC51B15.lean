import Appendix.RC51Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N51
open Cert
private def cols15_0 : List Nat := columnHints% 51 12 47
private theorem check15_0 : sample.check ((12,47),7752) entries=true := by
  apply check_from_cache sample ((12,47),7752) cols15_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_1 : List Nat := columnHints% 51 12 48
private theorem check15_1 : sample.check ((12,48),7485) entries=true := by
  apply check_from_cache sample ((12,48),7485) cols15_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check15_2 : sample.check ((13,32),7332) entries=true := by decide +kernel
private def cols15_3 : List Nat := columnHints% 51 13 33
private theorem check15_3 : sample.check ((13,33),7584) entries=true := by
  apply check_from_cache sample ((13,33),7584) cols15_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_4 : List Nat := columnHints% 51 13 34
private theorem check15_4 : sample.check ((13,34),7790) entries=true := by
  apply check_from_cache sample ((13,34),7790) cols15_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_5 : List Nat := columnHints% 51 13 35
private theorem check15_5 : sample.check ((13,35),7989) entries=true := by
  apply check_from_cache sample ((13,35),7989) cols15_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_6 : List Nat := columnHints% 51 13 36
private theorem check15_6 : sample.check ((13,36),8140) entries=true := by
  apply check_from_cache sample ((13,36),8140) cols15_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_7 : List Nat := columnHints% 51 13 37
private theorem check15_7 : sample.check ((13,37),8281) entries=true := by
  apply check_from_cache sample ((13,37),8281) cols15_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_8 : List Nat := columnHints% 51 13 38
private theorem check15_8 : sample.check ((13,38),8372) entries=true := by
  apply check_from_cache sample ((13,38),8372) cols15_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_9 : List Nat := columnHints% 51 13 39
private theorem check15_9 : sample.check ((13,39),8450) entries=true := by
  apply check_from_cache sample ((13,39),8450) cols15_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_10 : List Nat := columnHints% 51 13 40
private theorem check15_10 : sample.check ((13,40),8476) entries=true := by
  apply check_from_cache sample ((13,40),8476) cols15_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_11 : List Nat := columnHints% 51 13 41
private theorem check15_11 : sample.check ((13,41),8486) entries=true := by
  apply check_from_cache sample ((13,41),8486) cols15_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block15 : group15.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,47),7752) entries && (sample.check ((12,48),7485) entries && (sample.check ((13,32),7332) entries && (sample.check ((13,33),7584) entries && (sample.check ((13,34),7790) entries && (sample.check ((13,35),7989) entries && (sample.check ((13,36),8140) entries && (sample.check ((13,37),8281) entries && (sample.check ((13,38),8372) entries && (sample.check ((13,39),8450) entries && (sample.check ((13,40),8476) entries && (sample.check ((13,41),8486) entries && (true)))))))))))))=true
  simp only [check15_0,check15_1,check15_2,check15_3,check15_4,check15_5,check15_6,check15_7,check15_8,check15_9,check15_10,check15_11,Bool.true_and]
end Shortcuts.Appendix.N51
