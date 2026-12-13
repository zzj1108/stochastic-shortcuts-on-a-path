import Appendix.RC28Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N28
open Cert
private def cols3_0 : List Nat := columnHints% 28 5 17
private theorem check3_0 : sample.check ((5,17),1181) entries=true := by
  apply check_from_cache sample ((5,17),1181) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 28 5 18
private theorem check3_1 : sample.check ((5,18),1240) entries=true := by
  apply check_from_cache sample ((5,18),1240) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 28 5 19
private theorem check3_2 : sample.check ((5,19),1297) entries=true := by
  apply check_from_cache sample ((5,19),1297) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 28 5 20
private theorem check3_3 : sample.check ((5,20),1330) entries=true := by
  apply check_from_cache sample ((5,20),1330) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 28 5 21
private theorem check3_4 : sample.check ((5,21),1358) entries=true := by
  apply check_from_cache sample ((5,21),1358) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 28 5 22
private theorem check3_5 : sample.check ((5,22),1360) entries=true := by
  apply check_from_cache sample ((5,22),1360) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 28 5 23
private theorem check3_6 : sample.check ((5,23),1354) entries=true := by
  apply check_from_cache sample ((5,23),1354) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 28 5 24
private theorem check3_7 : sample.check ((5,24),1320) entries=true := by
  apply check_from_cache sample ((5,24),1320) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 28 5 25
private theorem check3_8 : sample.check ((5,25),1275) entries=true := by
  apply check_from_cache sample ((5,25),1275) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 28 5 26
private theorem check3_9 : sample.check ((5,26),1200) entries=true := by
  apply check_from_cache sample ((5,26),1200) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 28 6 17
private theorem check3_10 : sample.check ((6,17),1150) entries=true := by
  apply check_from_cache sample ((6,17),1150) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 28 6 18
private theorem check3_11 : sample.check ((6,18),1225) entries=true := by
  apply check_from_cache sample ((6,18),1225) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,17),1181) entries && (sample.check ((5,18),1240) entries && (sample.check ((5,19),1297) entries && (sample.check ((5,20),1330) entries && (sample.check ((5,21),1358) entries && (sample.check ((5,22),1360) entries && (sample.check ((5,23),1354) entries && (sample.check ((5,24),1320) entries && (sample.check ((5,25),1275) entries && (sample.check ((5,26),1200) entries && (sample.check ((6,17),1150) entries && (sample.check ((6,18),1225) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N28
