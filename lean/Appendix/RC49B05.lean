import Appendix.RC49Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N49
open Cert
private def cols5_0 : List Nat := columnHints% 49 5 45
private theorem check5_0 : sample.check ((5,45),6655) entries=true := by
  apply check_from_cache sample ((5,45),6655) cols5_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_1 : List Nat := columnHints% 49 5 46
private theorem check5_1 : sample.check ((5,46),6420) entries=true := by
  apply check_from_cache sample ((5,46),6420) cols5_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_2 : List Nat := columnHints% 49 6 29
private theorem check5_2 : sample.check ((6,29),6380) entries=true := by
  apply check_from_cache sample ((6,29),6380) cols5_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_3 : List Nat := columnHints% 49 6 30
private theorem check5_3 : sample.check ((6,30),6590) entries=true := by
  apply check_from_cache sample ((6,30),6590) cols5_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_4 : List Nat := columnHints% 49 6 31
private theorem check5_4 : sample.check ((6,31),6764) entries=true := by
  apply check_from_cache sample ((6,31),6764) cols5_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_5 : List Nat := columnHints% 49 6 32
private theorem check5_5 : sample.check ((6,32),6937) entries=true := by
  apply check_from_cache sample ((6,32),6937) cols5_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_6 : List Nat := columnHints% 49 6 33
private theorem check5_6 : sample.check ((6,33),7072) entries=true := by
  apply check_from_cache sample ((6,33),7072) cols5_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_7 : List Nat := columnHints% 49 6 34
private theorem check5_7 : sample.check ((6,34),7203) entries=true := by
  apply check_from_cache sample ((6,34),7203) cols5_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_8 : List Nat := columnHints% 49 6 35
private theorem check5_8 : sample.check ((6,35),7294) entries=true := by
  apply check_from_cache sample ((6,35),7294) cols5_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_9 : List Nat := columnHints% 49 6 36
private theorem check5_9 : sample.check ((6,36),7378) entries=true := by
  apply check_from_cache sample ((6,36),7378) cols5_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_10 : List Nat := columnHints% 49 6 37
private theorem check5_10 : sample.check ((6,37),7420) entries=true := by
  apply check_from_cache sample ((6,37),7420) cols5_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_11 : List Nat := columnHints% 49 6 38
private theorem check5_11 : sample.check ((6,38),7452) entries=true := by
  apply check_from_cache sample ((6,38),7452) cols5_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,45),6655) entries && (sample.check ((5,46),6420) entries && (sample.check ((6,29),6380) entries && (sample.check ((6,30),6590) entries && (sample.check ((6,31),6764) entries && (sample.check ((6,32),6937) entries && (sample.check ((6,33),7072) entries && (sample.check ((6,34),7203) entries && (sample.check ((6,35),7294) entries && (sample.check ((6,36),7378) entries && (sample.check ((6,37),7420) entries && (sample.check ((6,38),7452) entries && (true)))))))))))))=true
  simp only [check5_0,check5_1,check5_2,check5_3,check5_4,check5_5,check5_6,check5_7,check5_8,check5_9,check5_10,check5_11,Bool.true_and]
end Shortcuts.Appendix.N49
