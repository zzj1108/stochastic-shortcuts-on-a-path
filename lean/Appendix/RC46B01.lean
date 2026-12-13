import Appendix.RC46Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N46
open Cert
private theorem check1_0 : sample.check ((7,32),6032) entries=true := by decide +kernel
private def cols1_1 : List Nat := columnHints% 46 7 33
private theorem check1_1 : sample.check ((7,33),6130) entries=true := by
  apply check_from_cache sample ((7,33),6130) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 46 7 34
private theorem check1_2 : sample.check ((7,34),6188) entries=true := by
  apply check_from_cache sample ((7,34),6188) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 46 7 35
private theorem check1_3 : sample.check ((7,35),6237) entries=true := by
  apply check_from_cache sample ((7,35),6237) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 46 7 36
private theorem check1_4 : sample.check ((7,36),6244) entries=true := by
  apply check_from_cache sample ((7,36),6244) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 46 7 37
private theorem check1_5 : sample.check ((7,37),6239) entries=true := by
  apply check_from_cache sample ((7,37),6239) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 46 7 38
private theorem check1_6 : sample.check ((7,38),6190) entries=true := by
  apply check_from_cache sample ((7,38),6190) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 46 7 39
private theorem check1_7 : sample.check ((7,39),6126) entries=true := by
  apply check_from_cache sample ((7,39),6126) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check1_8 : sample.check ((7,40),6016) entries=true := by decide +kernel
private theorem check1_9 : sample.check ((8,32),6066) entries=true := by decide +kernel
private def cols1_10 : List Nat := columnHints% 46 8 33
private theorem check1_10 : sample.check ((8,33),6152) entries=true := by
  apply check_from_cache sample ((8,33),6152) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 46 8 34
private theorem check1_11 : sample.check ((8,34),6230) entries=true := by
  apply check_from_cache sample ((8,34),6230) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,32),6032) entries && (sample.check ((7,33),6130) entries && (sample.check ((7,34),6188) entries && (sample.check ((7,35),6237) entries && (sample.check ((7,36),6244) entries && (sample.check ((7,37),6239) entries && (sample.check ((7,38),6190) entries && (sample.check ((7,39),6126) entries && (sample.check ((7,40),6016) entries && (sample.check ((8,32),6066) entries && (sample.check ((8,33),6152) entries && (sample.check ((8,34),6230) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N46
