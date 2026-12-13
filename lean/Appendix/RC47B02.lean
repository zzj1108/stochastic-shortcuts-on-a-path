import Appendix.RC47Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N47
open Cert
private def cols2_0 : List Nat := columnHints% 47 3 35
private theorem check2_0 : sample.check ((3,35),6103) entries=true := by
  apply check_from_cache sample ((3,35),6103) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 47 3 36
private theorem check2_1 : sample.check ((3,36),6128) entries=true := by
  apply check_from_cache sample ((3,36),6128) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 47 3 37
private theorem check2_2 : sample.check ((3,37),6144) entries=true := by
  apply check_from_cache sample ((3,37),6144) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 47 3 38
private theorem check2_3 : sample.check ((3,38),6120) entries=true := by
  apply check_from_cache sample ((3,38),6120) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 47 3 39
private theorem check2_4 : sample.check ((3,39),6084) entries=true := by
  apply check_from_cache sample ((3,39),6084) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 47 3 40
private theorem check2_5 : sample.check ((3,40),6006) entries=true := by
  apply check_from_cache sample ((3,40),6006) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 47 3 41
private theorem check2_6 : sample.check ((3,41),5913) entries=true := by
  apply check_from_cache sample ((3,41),5913) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 47 3 42
private theorem check2_7 : sample.check ((3,42),5776) entries=true := by
  apply check_from_cache sample ((3,42),5776) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 47 3 43
private theorem check2_8 : sample.check ((3,43),5621) entries=true := by
  apply check_from_cache sample ((3,43),5621) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 47 4 29
private theorem check2_9 : sample.check ((4,29),5636) entries=true := by
  apply check_from_cache sample ((4,29),5636) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 47 4 30
private theorem check2_10 : sample.check ((4,30),5799) entries=true := by
  apply check_from_cache sample ((4,30),5799) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 47 4 31
private theorem check2_11 : sample.check ((4,31),5928) entries=true := by
  apply check_from_cache sample ((4,31),5928) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,35),6103) entries && (sample.check ((3,36),6128) entries && (sample.check ((3,37),6144) entries && (sample.check ((3,38),6120) entries && (sample.check ((3,39),6084) entries && (sample.check ((3,40),6006) entries && (sample.check ((3,41),5913) entries && (sample.check ((3,42),5776) entries && (sample.check ((3,43),5621) entries && (sample.check ((4,29),5636) entries && (sample.check ((4,30),5799) entries && (sample.check ((4,31),5928) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N47
