import Appendix.RC50Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N50
open Cert
private def cols10_0 : List Nat := columnHints% 50 7 43
private theorem check10_0 : sample.check ((7,43),7791) entries=true := by
  apply check_from_cache sample ((7,43),7791) cols10_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_1 : List Nat := columnHints% 50 7 44
private theorem check10_1 : sample.check ((7,44),7644) entries=true := by
  apply check_from_cache sample ((7,44),7644) cols10_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_2 : List Nat := columnHints% 50 7 45
private theorem check10_2 : sample.check ((7,45),7477) entries=true := by
  apply check_from_cache sample ((7,45),7477) cols10_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_3 : List Nat := columnHints% 50 7 46
private theorem check10_3 : sample.check ((7,46),7258) entries=true := by
  apply check_from_cache sample ((7,46),7258) cols10_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_4 : List Nat := columnHints% 50 7 47
private theorem check10_4 : sample.check ((7,47),7016) entries=true := by
  apply check_from_cache sample ((7,47),7016) cols10_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_5 : List Nat := columnHints% 50 7 48
private theorem check10_5 : sample.check ((7,48),6720) entries=true := by
  apply check_from_cache sample ((7,48),6720) cols10_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_6 : List Nat := columnHints% 50 8 28
private theorem check10_6 : sample.check ((8,28),6477) entries=true := by
  apply check_from_cache sample ((8,28),6477) cols10_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_7 : List Nat := columnHints% 50 8 29
private theorem check10_7 : sample.check ((8,29),6720) entries=true := by
  apply check_from_cache sample ((8,29),6720) cols10_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_8 : List Nat := columnHints% 50 8 30
private theorem check10_8 : sample.check ((8,30),6965) entries=true := by
  apply check_from_cache sample ((8,30),6965) cols10_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_9 : List Nat := columnHints% 50 8 31
private theorem check10_9 : sample.check ((8,31),7172) entries=true := by
  apply check_from_cache sample ((8,31),7172) cols10_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_10 : List Nat := columnHints% 50 8 32
private theorem check10_10 : sample.check ((8,32),7378) entries=true := by
  apply check_from_cache sample ((8,32),7378) cols10_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_11 : List Nat := columnHints% 50 8 33
private theorem check10_11 : sample.check ((8,33),7544) entries=true := by
  apply check_from_cache sample ((8,33),7544) cols10_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block10 : group10.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,43),7791) entries && (sample.check ((7,44),7644) entries && (sample.check ((7,45),7477) entries && (sample.check ((7,46),7258) entries && (sample.check ((7,47),7016) entries && (sample.check ((7,48),6720) entries && (sample.check ((8,28),6477) entries && (sample.check ((8,29),6720) entries && (sample.check ((8,30),6965) entries && (sample.check ((8,31),7172) entries && (sample.check ((8,32),7378) entries && (sample.check ((8,33),7544) entries && (true)))))))))))))=true
  simp only [check10_0,check10_1,check10_2,check10_3,check10_4,check10_5,check10_6,check10_7,check10_8,check10_9,check10_10,check10_11,Bool.true_and]
end Shortcuts.Appendix.N50
