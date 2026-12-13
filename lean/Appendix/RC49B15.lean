import Appendix.RC49Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N49
open Cert
private def cols15_0 : List Nat := columnHints% 49 12 36
private theorem check15_0 : sample.check ((12,36),7418) entries=true := by
  apply check_from_cache sample ((12,36),7418) cols15_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_1 : List Nat := columnHints% 49 12 37
private theorem check15_1 : sample.check ((12,37),7484) entries=true := by
  apply check_from_cache sample ((12,37),7484) cols15_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_2 : List Nat := columnHints% 49 12 38
private theorem check15_2 : sample.check ((12,38),7537) entries=true := by
  apply check_from_cache sample ((12,38),7537) cols15_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_3 : List Nat := columnHints% 49 12 39
private theorem check15_3 : sample.check ((12,39),7540) entries=true := by
  apply check_from_cache sample ((12,39),7540) cols15_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_4 : List Nat := columnHints% 49 12 40
private theorem check15_4 : sample.check ((12,40),7527) entries=true := by
  apply check_from_cache sample ((12,40),7527) cols15_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_5 : List Nat := columnHints% 49 12 41
private theorem check15_5 : sample.check ((12,41),7462) entries=true := by
  apply check_from_cache sample ((12,41),7462) cols15_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_6 : List Nat := columnHints% 49 12 42
private theorem check15_6 : sample.check ((12,42),7378) entries=true := by
  apply check_from_cache sample ((12,42),7378) cols15_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_7 : List Nat := columnHints% 49 12 43
private theorem check15_7 : sample.check ((12,43),7240) entries=true := by
  apply check_from_cache sample ((12,43),7240) cols15_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_8 : List Nat := columnHints% 49 12 44
private theorem check15_8 : sample.check ((12,44),7080) entries=true := by
  apply check_from_cache sample ((12,44),7080) cols15_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_9 : List Nat := columnHints% 49 12 45
private theorem check15_9 : sample.check ((12,45),6864) entries=true := by
  apply check_from_cache sample ((12,45),6864) cols15_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_10 : List Nat := columnHints% 49 12 46
private theorem check15_10 : sample.check ((12,46),6623) entries=true := by
  apply check_from_cache sample ((12,46),6623) cols15_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check15_11 : sample.check ((13,31),6472) entries=true := by decide +kernel
theorem block15 : group15.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,36),7418) entries && (sample.check ((12,37),7484) entries && (sample.check ((12,38),7537) entries && (sample.check ((12,39),7540) entries && (sample.check ((12,40),7527) entries && (sample.check ((12,41),7462) entries && (sample.check ((12,42),7378) entries && (sample.check ((12,43),7240) entries && (sample.check ((12,44),7080) entries && (sample.check ((12,45),6864) entries && (sample.check ((12,46),6623) entries && (sample.check ((13,31),6472) entries && (true)))))))))))))=true
  simp only [check15_0,check15_1,check15_2,check15_3,check15_4,check15_5,check15_6,check15_7,check15_8,check15_9,check15_10,check15_11,Bool.true_and]
end Shortcuts.Appendix.N49
