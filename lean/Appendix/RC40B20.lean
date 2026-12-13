import Appendix.RC40Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N40
open Cert
private def cols20_0 : List Nat := columnHints% 40 13 35
private theorem check20_0 : sample.check ((13,35),3655) entries=true := by
  apply check_from_cache sample ((13,35),3655) cols20_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_1 : List Nat := columnHints% 40 13 36
private theorem check20_1 : sample.check ((13,36),3542) entries=true := by
  apply check_from_cache sample ((13,36),3542) cols20_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_2 : List Nat := columnHints% 40 13 37
private theorem check20_2 : sample.check ((13,37),3408) entries=true := by
  apply check_from_cache sample ((13,37),3408) cols20_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check20_3 : sample.check ((13,38),3224) entries=true := by decide +kernel
private theorem check20_4 : sample.check ((13,39),3016) entries=true := by decide +kernel
private theorem check20_5 : sample.check ((14,26),3065) entries=true := by decide +kernel
private theorem check20_6 : sample.check ((14,27),3220) entries=true := by decide +kernel
private def cols20_7 : List Nat := columnHints% 40 14 28
private theorem check20_7 : sample.check ((14,28),3367) entries=true := by
  apply check_from_cache sample ((14,28),3367) cols20_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_8 : List Nat := columnHints% 40 14 29
private theorem check20_8 : sample.check ((14,29),3472) entries=true := by
  apply check_from_cache sample ((14,29),3472) cols20_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_9 : List Nat := columnHints% 40 14 30
private theorem check20_9 : sample.check ((14,30),3566) entries=true := by
  apply check_from_cache sample ((14,30),3566) cols20_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_10 : List Nat := columnHints% 40 14 31
private theorem check20_10 : sample.check ((14,31),3616) entries=true := by
  apply check_from_cache sample ((14,31),3616) cols20_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_11 : List Nat := columnHints% 40 14 32
private theorem check20_11 : sample.check ((14,32),3652) entries=true := by
  apply check_from_cache sample ((14,32),3652) cols20_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block20 : group20.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,35),3655) entries && (sample.check ((13,36),3542) entries && (sample.check ((13,37),3408) entries && (sample.check ((13,38),3224) entries && (sample.check ((13,39),3016) entries && (sample.check ((14,26),3065) entries && (sample.check ((14,27),3220) entries && (sample.check ((14,28),3367) entries && (sample.check ((14,29),3472) entries && (sample.check ((14,30),3566) entries && (sample.check ((14,31),3616) entries && (sample.check ((14,32),3652) entries && (true)))))))))))))=true
  simp only [check20_0,check20_1,check20_2,check20_3,check20_4,check20_5,check20_6,check20_7,check20_8,check20_9,check20_10,check20_11,Bool.true_and]
end Shortcuts.Appendix.N40
