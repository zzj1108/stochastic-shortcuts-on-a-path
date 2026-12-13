import Appendix.RC60Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N60
open Cert
private def cols20_0 : List Nat := columnHints% 60 16 51
private theorem check20_0 : sample.check ((16,51),13634) entries=true := by
  apply check_from_cache sample ((16,51),13634) cols20_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_1 : List Nat := columnHints% 60 16 52
private theorem check20_1 : sample.check ((16,52),13481) entries=true := by
  apply check_from_cache sample ((16,52),13481) cols20_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_2 : List Nat := columnHints% 60 16 53
private theorem check20_2 : sample.check ((16,53),13260) entries=true := by
  apply check_from_cache sample ((16,53),13260) cols20_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_3 : List Nat := columnHints% 60 16 54
private theorem check20_3 : sample.check ((16,54),13011) entries=true := by
  apply check_from_cache sample ((16,54),13011) cols20_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check20_4 : sample.check ((16,55),12692) entries=true := by decide +kernel
private theorem check20_5 : sample.check ((16,56),12342) entries=true := by decide +kernel
private theorem check20_6 : sample.check ((17,40),12430) entries=true := by decide +kernel
private theorem check20_7 : sample.check ((17,41),12728) entries=true := by decide +kernel
private def cols20_8 : List Nat := columnHints% 60 17 42
private theorem check20_8 : sample.check ((17,42),12968) entries=true := by
  apply check_from_cache sample ((17,42),12968) cols20_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_9 : List Nat := columnHints% 60 17 43
private theorem check20_9 : sample.check ((17,43),13196) entries=true := by
  apply check_from_cache sample ((17,43),13196) cols20_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_10 : List Nat := columnHints% 60 17 44
private theorem check20_10 : sample.check ((17,44),13364) entries=true := by
  apply check_from_cache sample ((17,44),13364) cols20_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_11 : List Nat := columnHints% 60 17 45
private theorem check20_11 : sample.check ((17,45),13517) entries=true := by
  apply check_from_cache sample ((17,45),13517) cols20_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block20 : group20.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((16,51),13634) entries && (sample.check ((16,52),13481) entries && (sample.check ((16,53),13260) entries && (sample.check ((16,54),13011) entries && (sample.check ((16,55),12692) entries && (sample.check ((16,56),12342) entries && (sample.check ((17,40),12430) entries && (sample.check ((17,41),12728) entries && (sample.check ((17,42),12968) entries && (sample.check ((17,43),13196) entries && (sample.check ((17,44),13364) entries && (sample.check ((17,45),13517) entries && (true)))))))))))))=true
  simp only [check20_0,check20_1,check20_2,check20_3,check20_4,check20_5,check20_6,check20_7,check20_8,check20_9,check20_10,check20_11,Bool.true_and]
end Shortcuts.Appendix.N60
