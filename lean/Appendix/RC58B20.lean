import Appendix.RC58Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N58
open Cert
private def cols20_0 : List Nat := columnHints% 58 14 50
private theorem check20_0 : sample.check ((14,50),12343) entries=true := by
  apply check_from_cache sample ((14,50),12343) cols20_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_1 : List Nat := columnHints% 58 14 51
private theorem check20_1 : sample.check ((14,51),12144) entries=true := by
  apply check_from_cache sample ((14,51),12144) cols20_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_2 : List Nat := columnHints% 58 14 52
private theorem check20_2 : sample.check ((14,52),11919) entries=true := by
  apply check_from_cache sample ((14,52),11919) cols20_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_3 : List Nat := columnHints% 58 14 53
private theorem check20_3 : sample.check ((14,53),11628) entries=true := by
  apply check_from_cache sample ((14,53),11628) cols20_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_4 : List Nat := columnHints% 58 14 54
private theorem check20_4 : sample.check ((14,54),11308) entries=true := by
  apply check_from_cache sample ((14,54),11308) cols20_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check20_5 : sample.check ((14,55),10920) entries=true := by decide +kernel
private theorem check20_6 : sample.check ((15,36),10700) entries=true := by decide +kernel
private def cols20_7 : List Nat := columnHints% 58 15 37
private theorem check20_7 : sample.check ((15,37),11041) entries=true := by
  apply check_from_cache sample ((15,37),11041) cols20_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_8 : List Nat := columnHints% 58 15 38
private theorem check20_8 : sample.check ((15,38),11330) entries=true := by
  apply check_from_cache sample ((15,38),11330) cols20_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_9 : List Nat := columnHints% 58 15 39
private theorem check20_9 : sample.check ((15,39),11612) entries=true := by
  apply check_from_cache sample ((15,39),11612) cols20_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_10 : List Nat := columnHints% 58 15 40
private theorem check20_10 : sample.check ((15,40),11840) entries=true := by
  apply check_from_cache sample ((15,40),11840) cols20_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_11 : List Nat := columnHints% 58 15 41
private theorem check20_11 : sample.check ((15,41),12058) entries=true := by
  apply check_from_cache sample ((15,41),12058) cols20_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block20 : group20.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((14,50),12343) entries && (sample.check ((14,51),12144) entries && (sample.check ((14,52),11919) entries && (sample.check ((14,53),11628) entries && (sample.check ((14,54),11308) entries && (sample.check ((14,55),10920) entries && (sample.check ((15,36),10700) entries && (sample.check ((15,37),11041) entries && (sample.check ((15,38),11330) entries && (sample.check ((15,39),11612) entries && (sample.check ((15,40),11840) entries && (sample.check ((15,41),12058) entries && (true)))))))))))))=true
  simp only [check20_0,check20_1,check20_2,check20_3,check20_4,check20_5,check20_6,check20_7,check20_8,check20_9,check20_10,check20_11,Bool.true_and]
end Shortcuts.Appendix.N58
