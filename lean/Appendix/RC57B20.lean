import Appendix.RC57Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N57
open Cert
private def cols20_0 : List Nat := columnHints% 57 16 42
private theorem check20_0 : sample.check ((16,42),11489) entries=true := by
  apply check_from_cache sample ((16,42),11489) cols20_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_1 : List Nat := columnHints% 57 16 43
private theorem check20_1 : sample.check ((16,43),11596) entries=true := by
  apply check_from_cache sample ((16,43),11596) cols20_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_2 : List Nat := columnHints% 57 16 44
private theorem check20_2 : sample.check ((16,44),11687) entries=true := by
  apply check_from_cache sample ((16,44),11687) cols20_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_3 : List Nat := columnHints% 57 16 45
private theorem check20_3 : sample.check ((16,45),11718) entries=true := by
  apply check_from_cache sample ((16,45),11718) cols20_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_4 : List Nat := columnHints% 57 16 46
private theorem check20_4 : sample.check ((16,46),11730) entries=true := by
  apply check_from_cache sample ((16,46),11730) cols20_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_5 : List Nat := columnHints% 57 16 47
private theorem check20_5 : sample.check ((16,47),11680) entries=true := by
  apply check_from_cache sample ((16,47),11680) cols20_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_6 : List Nat := columnHints% 57 16 48
private theorem check20_6 : sample.check ((16,48),11608) entries=true := by
  apply check_from_cache sample ((16,48),11608) cols20_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_7 : List Nat := columnHints% 57 16 49
private theorem check20_7 : sample.check ((16,49),11472) entries=true := by
  apply check_from_cache sample ((16,49),11472) cols20_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_8 : List Nat := columnHints% 57 16 50
private theorem check20_8 : sample.check ((16,50),11311) entries=true := by
  apply check_from_cache sample ((16,50),11311) cols20_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_9 : List Nat := columnHints% 57 16 51
private theorem check20_9 : sample.check ((16,51),11084) entries=true := by
  apply check_from_cache sample ((16,51),11084) cols20_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check20_10 : sample.check ((16,52),10829) entries=true := by decide +kernel
private theorem check20_11 : sample.check ((16,53),10506) entries=true := by decide +kernel
theorem block20 : group20.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((16,42),11489) entries && (sample.check ((16,43),11596) entries && (sample.check ((16,44),11687) entries && (sample.check ((16,45),11718) entries && (sample.check ((16,46),11730) entries && (sample.check ((16,47),11680) entries && (sample.check ((16,48),11608) entries && (sample.check ((16,49),11472) entries && (sample.check ((16,50),11311) entries && (sample.check ((16,51),11084) entries && (sample.check ((16,52),10829) entries && (sample.check ((16,53),10506) entries && (true)))))))))))))=true
  simp only [check20_0,check20_1,check20_2,check20_3,check20_4,check20_5,check20_6,check20_7,check20_8,check20_9,check20_10,check20_11,Bool.true_and]
end Shortcuts.Appendix.N57
