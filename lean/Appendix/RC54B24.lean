import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private def cols24_0 : List Nat := columnHints% 54 15 46
private theorem check24_0 : sample.check ((15,46),9790) entries=true := by
  apply check_from_cache sample ((15,46),9790) cols24_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols24_1 : List Nat := columnHints% 54 15 47
private theorem check24_1 : sample.check ((15,47),9662) entries=true := by
  apply check_from_cache sample ((15,47),9662) cols24_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols24_2 : List Nat := columnHints% 54 15 48
private theorem check24_2 : sample.check ((15,48),9472) entries=true := by
  apply check_from_cache sample ((15,48),9472) cols24_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols24_3 : List Nat := columnHints% 54 15 49
private theorem check24_3 : sample.check ((15,49),9256) entries=true := by
  apply check_from_cache sample ((15,49),9256) cols24_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols24_4 : List Nat := columnHints% 54 15 50
private theorem check24_4 : sample.check ((15,50),8976) entries=true := by
  apply check_from_cache sample ((15,50),8976) cols24_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check24_5 : sample.check ((15,51),8667) entries=true := by decide +kernel
private theorem check24_6 : sample.check ((15,52),8292) entries=true := by decide +kernel
private theorem check24_7 : sample.check ((16,34),8288) entries=true := by decide +kernel
private theorem check24_8 : sample.check ((16,35),8574) entries=true := by decide +kernel
private def cols24_9 : List Nat := columnHints% 54 16 36
private theorem check24_9 : sample.check ((16,36),8853) entries=true := by
  apply check_from_cache sample ((16,36),8853) cols24_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols24_10 : List Nat := columnHints% 54 16 37
private theorem check24_10 : sample.check ((16,37),9080) entries=true := by
  apply check_from_cache sample ((16,37),9080) cols24_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols24_11 : List Nat := columnHints% 54 16 38
private theorem check24_11 : sample.check ((16,38),9297) entries=true := by
  apply check_from_cache sample ((16,38),9297) cols24_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block24 : group24.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((15,46),9790) entries && (sample.check ((15,47),9662) entries && (sample.check ((15,48),9472) entries && (sample.check ((15,49),9256) entries && (sample.check ((15,50),8976) entries && (sample.check ((15,51),8667) entries && (sample.check ((15,52),8292) entries && (sample.check ((16,34),8288) entries && (sample.check ((16,35),8574) entries && (sample.check ((16,36),8853) entries && (sample.check ((16,37),9080) entries && (sample.check ((16,38),9297) entries && (true)))))))))))))=true
  simp only [check24_0,check24_1,check24_2,check24_3,check24_4,check24_5,check24_6,check24_7,check24_8,check24_9,check24_10,check24_11,Bool.true_and]
end Shortcuts.Appendix.N54
