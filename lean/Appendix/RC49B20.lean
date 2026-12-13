import Appendix.RC49Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N49
open Cert
private def cols20_0 : List Nat := columnHints% 49 16 38
private theorem check20_0 : sample.check ((16,38),7012) entries=true := by
  apply check_from_cache sample ((16,38),7012) cols20_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_1 : List Nat := columnHints% 49 16 39
private theorem check20_1 : sample.check ((16,39),7040) entries=true := by
  apply check_from_cache sample ((16,39),7040) cols20_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_2 : List Nat := columnHints% 49 16 40
private theorem check20_2 : sample.check ((16,40),7050) entries=true := by
  apply check_from_cache sample ((16,40),7050) cols20_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check20_3 : sample.check ((16,41),7004) entries=true := by decide +kernel
private theorem check20_4 : sample.check ((16,42),6937) entries=true := by decide +kernel
private theorem check20_5 : sample.check ((16,43),6812) entries=true := by decide +kernel
private theorem check20_6 : sample.check ((16,44),6663) entries=true := by decide +kernel
private theorem check20_7 : sample.check ((16,45),6454) entries=true := by decide +kernel
private theorem check20_8 : sample.check ((17,35),6472) entries=true := by decide +kernel
private theorem check20_9 : sample.check ((17,36),6612) entries=true := by decide +kernel
private theorem check20_10 : sample.check ((17,37),6738) entries=true := by decide +kernel
private theorem check20_11 : sample.check ((17,38),6810) entries=true := by decide +kernel
theorem block20 : group20.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((16,38),7012) entries && (sample.check ((16,39),7040) entries && (sample.check ((16,40),7050) entries && (sample.check ((16,41),7004) entries && (sample.check ((16,42),6937) entries && (sample.check ((16,43),6812) entries && (sample.check ((16,44),6663) entries && (sample.check ((16,45),6454) entries && (sample.check ((17,35),6472) entries && (sample.check ((17,36),6612) entries && (sample.check ((17,37),6738) entries && (sample.check ((17,38),6810) entries && (true)))))))))))))=true
  simp only [check20_0,check20_1,check20_2,check20_3,check20_4,check20_5,check20_6,check20_7,check20_8,check20_9,check20_10,check20_11,Bool.true_and]
end Shortcuts.Appendix.N49
