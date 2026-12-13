import Appendix.RC44Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N44
open Cert
private def cols24_0 : List Nat := columnHints% 44 16 36
private theorem check24_0 : sample.check ((16,36),4813) entries=true := by
  apply check_from_cache sample ((16,36),4813) cols24_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check24_1 : sample.check ((16,37),4780) entries=true := by decide +kernel
private theorem check24_2 : sample.check ((16,38),4727) entries=true := by decide +kernel
private theorem check24_3 : sample.check ((16,39),4620) entries=true := by decide +kernel
private theorem check24_4 : sample.check ((16,40),4490) entries=true := by decide +kernel
private theorem check24_5 : sample.check ((16,41),4304) entries=true := by decide +kernel
private theorem check24_6 : sample.check ((16,42),4092) entries=true := by decide +kernel
private theorem check24_7 : sample.check ((17,31),4213) entries=true := by decide +kernel
private theorem check24_8 : sample.check ((17,32),4354) entries=true := by decide +kernel
private theorem check24_9 : sample.check ((17,33),4482) entries=true := by decide +kernel
private theorem check24_10 : sample.check ((17,34),4560) entries=true := by decide +kernel
private theorem check24_11 : sample.check ((17,35),4622) entries=true := by decide +kernel
theorem block24 : group24.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((16,36),4813) entries && (sample.check ((16,37),4780) entries && (sample.check ((16,38),4727) entries && (sample.check ((16,39),4620) entries && (sample.check ((16,40),4490) entries && (sample.check ((16,41),4304) entries && (sample.check ((16,42),4092) entries && (sample.check ((17,31),4213) entries && (sample.check ((17,32),4354) entries && (sample.check ((17,33),4482) entries && (sample.check ((17,34),4560) entries && (sample.check ((17,35),4622) entries && (true)))))))))))))=true
  simp only [check24_0,check24_1,check24_2,check24_3,check24_4,check24_5,check24_6,check24_7,check24_8,check24_9,check24_10,check24_11,Bool.true_and]
end Shortcuts.Appendix.N44
