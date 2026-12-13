import Appendix.RC49Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N49
open Cert
private def cols16_0 : List Nat := columnHints% 49 13 32
private theorem check16_0 : sample.check ((13,32),6684) entries=true := by
  apply check_from_cache sample ((13,32),6684) cols16_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_1 : List Nat := columnHints% 49 13 33
private theorem check16_1 : sample.check ((13,33),6890) entries=true := by
  apply check_from_cache sample ((13,33),6890) cols16_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_2 : List Nat := columnHints% 49 13 34
private theorem check16_2 : sample.check ((13,34),7050) entries=true := by
  apply check_from_cache sample ((13,34),7050) cols16_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_3 : List Nat := columnHints% 49 13 35
private theorem check16_3 : sample.check ((13,35),7201) entries=true := by
  apply check_from_cache sample ((13,35),7201) cols16_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_4 : List Nat := columnHints% 49 13 36
private theorem check16_4 : sample.check ((13,36),7304) entries=true := by
  apply check_from_cache sample ((13,36),7304) cols16_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_5 : List Nat := columnHints% 49 13 37
private theorem check16_5 : sample.check ((13,37),7395) entries=true := by
  apply check_from_cache sample ((13,37),7395) cols16_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_6 : List Nat := columnHints% 49 13 38
private theorem check16_6 : sample.check ((13,38),7436) entries=true := by
  apply check_from_cache sample ((13,38),7436) cols16_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_7 : List Nat := columnHints% 49 13 39
private theorem check16_7 : sample.check ((13,39),7462) entries=true := by
  apply check_from_cache sample ((13,39),7462) cols16_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_8 : List Nat := columnHints% 49 13 40
private theorem check16_8 : sample.check ((13,40),7436) entries=true := by
  apply check_from_cache sample ((13,40),7436) cols16_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_9 : List Nat := columnHints% 49 13 41
private theorem check16_9 : sample.check ((13,41),7392) entries=true := by
  apply check_from_cache sample ((13,41),7392) cols16_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_10 : List Nat := columnHints% 49 13 42
private theorem check16_10 : sample.check ((13,42),7294) entries=true := by
  apply check_from_cache sample ((13,42),7294) cols16_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_11 : List Nat := columnHints% 49 13 43
private theorem check16_11 : sample.check ((13,43),7175) entries=true := by
  apply check_from_cache sample ((13,43),7175) cols16_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block16 : group16.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,32),6684) entries && (sample.check ((13,33),6890) entries && (sample.check ((13,34),7050) entries && (sample.check ((13,35),7201) entries && (sample.check ((13,36),7304) entries && (sample.check ((13,37),7395) entries && (sample.check ((13,38),7436) entries && (sample.check ((13,39),7462) entries && (sample.check ((13,40),7436) entries && (sample.check ((13,41),7392) entries && (sample.check ((13,42),7294) entries && (sample.check ((13,43),7175) entries && (true)))))))))))))=true
  simp only [check16_0,check16_1,check16_2,check16_3,check16_4,check16_5,check16_6,check16_7,check16_8,check16_9,check16_10,check16_11,Bool.true_and]
end Shortcuts.Appendix.N49
