import Appendix.RC50Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N50
open Cert
private def cols2_0 : List Nat := columnHints% 50 2 41
private theorem check2_0 : sample.check ((2,41),7068) entries=true := by
  apply check_from_cache sample ((2,41),7068) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 50 2 42
private theorem check2_1 : sample.check ((2,42),7016) entries=true := by
  apply check_from_cache sample ((2,42),7016) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 50 2 43
private theorem check2_2 : sample.check ((2,43),6920) entries=true := by
  apply check_from_cache sample ((2,43),6920) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 50 2 44
private theorem check2_3 : sample.check ((2,44),6808) entries=true := by
  apply check_from_cache sample ((2,44),6808) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 50 2 45
private theorem check2_4 : sample.check ((2,45),6650) entries=true := by
  apply check_from_cache sample ((2,45),6650) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 50 2 46
private theorem check2_5 : sample.check ((2,46),6473) entries=true := by
  apply check_from_cache sample ((2,46),6473) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 50 3 31
private theorem check2_6 : sample.check ((3,31),6589) entries=true := by
  apply check_from_cache sample ((3,31),6589) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 50 3 32
private theorem check2_7 : sample.check ((3,32),6748) entries=true := by
  apply check_from_cache sample ((3,32),6748) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 50 3 33
private theorem check2_8 : sample.check ((3,33),6907) entries=true := by
  apply check_from_cache sample ((3,33),6907) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 50 3 34
private theorem check2_9 : sample.check ((3,34),7030) entries=true := by
  apply check_from_cache sample ((3,34),7030) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 50 3 35
private theorem check2_10 : sample.check ((3,35),7150) entries=true := by
  apply check_from_cache sample ((3,35),7150) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 50 3 36
private theorem check2_11 : sample.check ((3,36),7232) entries=true := by
  apply check_from_cache sample ((3,36),7232) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,41),7068) entries && (sample.check ((2,42),7016) entries && (sample.check ((2,43),6920) entries && (sample.check ((2,44),6808) entries && (sample.check ((2,45),6650) entries && (sample.check ((2,46),6473) entries && (sample.check ((3,31),6589) entries && (sample.check ((3,32),6748) entries && (sample.check ((3,33),6907) entries && (sample.check ((3,34),7030) entries && (sample.check ((3,35),7150) entries && (sample.check ((3,36),7232) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N50
