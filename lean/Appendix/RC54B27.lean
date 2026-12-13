import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private def cols27_0 : List Nat := columnHints% 54 17 46
private theorem check27_0 : sample.check ((17,46),9492) entries=true := by
  apply check_from_cache sample ((17,46),9492) cols27_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols27_1 : List Nat := columnHints% 54 17 47
private theorem check27_1 : sample.check ((17,47),9373) entries=true := by
  apply check_from_cache sample ((17,47),9373) cols27_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols27_2 : List Nat := columnHints% 54 17 48
private theorem check27_2 : sample.check ((17,48),9190) entries=true := by
  apply check_from_cache sample ((17,48),9190) cols27_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check27_3 : sample.check ((17,49),8980) entries=true := by decide +kernel
private theorem check27_4 : sample.check ((17,50),8704) entries=true := by decide +kernel
private theorem check27_5 : sample.check ((17,51),8398) entries=true := by decide +kernel
private theorem check27_6 : sample.check ((18,36),8322) entries=true := by decide +kernel
private theorem check27_7 : sample.check ((18,37),8574) entries=true := by decide +kernel
private theorem check27_8 : sample.check ((18,38),8815) entries=true := by decide +kernel
private theorem check27_9 : sample.check ((18,39),9000) entries=true := by decide +kernel
private def cols27_10 : List Nat := columnHints% 54 18 40
private theorem check27_10 : sample.check ((18,40),9171) entries=true := by
  apply check_from_cache sample ((18,40),9171) cols27_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols27_11 : List Nat := columnHints% 54 18 41
private theorem check27_11 : sample.check ((18,41),9284) entries=true := by
  apply check_from_cache sample ((18,41),9284) cols27_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block27 : group27.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((17,46),9492) entries && (sample.check ((17,47),9373) entries && (sample.check ((17,48),9190) entries && (sample.check ((17,49),8980) entries && (sample.check ((17,50),8704) entries && (sample.check ((17,51),8398) entries && (sample.check ((18,36),8322) entries && (sample.check ((18,37),8574) entries && (sample.check ((18,38),8815) entries && (sample.check ((18,39),9000) entries && (sample.check ((18,40),9171) entries && (sample.check ((18,41),9284) entries && (true)))))))))))))=true
  simp only [check27_0,check27_1,check27_2,check27_3,check27_4,check27_5,check27_6,check27_7,check27_8,check27_9,check27_10,check27_11,Bool.true_and]
end Shortcuts.Appendix.N54
