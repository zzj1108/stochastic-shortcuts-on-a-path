import Appendix.RC46Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N46
open Cert
private def cols2_0 : List Nat := columnHints% 46 8 35
private theorem check2_0 : sample.check ((8,35),6266) entries=true := by
  apply check_from_cache sample ((8,35),6266) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 46 8 36
private theorem check2_1 : sample.check ((8,36),6291) entries=true := by
  apply check_from_cache sample ((8,36),6291) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 46 8 37
private theorem check2_2 : sample.check ((8,37),6272) entries=true := by
  apply check_from_cache sample ((8,37),6272) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 46 8 38
private theorem check2_3 : sample.check ((8,38),6239) entries=true := by
  apply check_from_cache sample ((8,38),6239) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 46 8 39
private theorem check2_4 : sample.check ((8,39),6160) entries=true := by
  apply check_from_cache sample ((8,39),6160) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check2_5 : sample.check ((8,40),6064) entries=true := by decide +kernel
private theorem check2_6 : sample.check ((9,32),6050) entries=true := by decide +kernel
private theorem check2_7 : sample.check ((9,33),6158) entries=true := by decide +kernel
private def cols2_8 : List Nat := columnHints% 46 9 34
private theorem check2_8 : sample.check ((9,34),6224) entries=true := by
  apply check_from_cache sample ((9,34),6224) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 46 9 35
private theorem check2_9 : sample.check ((9,35),6280) entries=true := by
  apply check_from_cache sample ((9,35),6280) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 46 9 36
private theorem check2_10 : sample.check ((9,36),6292) entries=true := by
  apply check_from_cache sample ((9,36),6292) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 46 9 37
private theorem check2_11 : sample.check ((9,37),6291) entries=true := by
  apply check_from_cache sample ((9,37),6291) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,35),6266) entries && (sample.check ((8,36),6291) entries && (sample.check ((8,37),6272) entries && (sample.check ((8,38),6239) entries && (sample.check ((8,39),6160) entries && (sample.check ((8,40),6064) entries && (sample.check ((9,32),6050) entries && (sample.check ((9,33),6158) entries && (sample.check ((9,34),6224) entries && (sample.check ((9,35),6280) entries && (sample.check ((9,36),6292) entries && (sample.check ((9,37),6291) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N46
