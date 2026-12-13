import Appendix.RC25Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N25
open Cert
private def cols2_0 : List Nat := columnHints% 25 1 24
private theorem check2_0 : sample.check ((1,24),704) entries=true := by
  apply check_from_cache sample ((1,24),704) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 25 2 12
private theorem check2_1 : sample.check ((2,12),621) entries=true := by
  apply check_from_cache sample ((2,12),621) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 25 2 13
private theorem check2_2 : sample.check ((2,13),680) entries=true := by
  apply check_from_cache sample ((2,13),680) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 25 2 14
private theorem check2_3 : sample.check ((2,14),743) entries=true := by
  apply check_from_cache sample ((2,14),743) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 25 2 15
private theorem check2_4 : sample.check ((2,15),790) entries=true := by
  apply check_from_cache sample ((2,15),790) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 25 2 16
private theorem check2_5 : sample.check ((2,16),838) entries=true := by
  apply check_from_cache sample ((2,16),838) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 25 2 17
private theorem check2_6 : sample.check ((2,17),868) entries=true := by
  apply check_from_cache sample ((2,17),868) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 25 2 18
private theorem check2_7 : sample.check ((2,18),896) entries=true := by
  apply check_from_cache sample ((2,18),896) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 25 2 19
private theorem check2_8 : sample.check ((2,19),904) entries=true := by
  apply check_from_cache sample ((2,19),904) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 25 2 20
private theorem check2_9 : sample.check ((2,20),907) entries=true := by
  apply check_from_cache sample ((2,20),907) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 25 2 21
private theorem check2_10 : sample.check ((2,21),888) entries=true := by
  apply check_from_cache sample ((2,21),888) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 25 2 22
private theorem check2_11 : sample.check ((2,22),861) entries=true := by
  apply check_from_cache sample ((2,22),861) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((1,24),704) entries && (sample.check ((2,12),621) entries && (sample.check ((2,13),680) entries && (sample.check ((2,14),743) entries && (sample.check ((2,15),790) entries && (sample.check ((2,16),838) entries && (sample.check ((2,17),868) entries && (sample.check ((2,18),896) entries && (sample.check ((2,19),904) entries && (sample.check ((2,20),907) entries && (sample.check ((2,21),888) entries && (sample.check ((2,22),861) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N25
