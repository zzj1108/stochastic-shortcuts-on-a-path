import Appendix.RC26Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N26
open Cert
private def cols3_0 : List Nat := columnHints% 26 2 20
private theorem check3_0 : sample.check ((2,20),1022) entries=true := by
  apply check_from_cache sample ((2,20),1022) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 26 2 21
private theorem check3_1 : sample.check ((2,21),1014) entries=true := by
  apply check_from_cache sample ((2,21),1014) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 26 2 22
private theorem check3_2 : sample.check ((2,22),999) entries=true := by
  apply check_from_cache sample ((2,22),999) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 26 2 23
private theorem check3_3 : sample.check ((2,23),960) entries=true := by
  apply check_from_cache sample ((2,23),960) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 26 2 24
private theorem check3_4 : sample.check ((2,24),911) entries=true := by
  apply check_from_cache sample ((2,24),911) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 26 2 25
private theorem check3_5 : sample.check ((2,25),836) entries=true := by
  apply check_from_cache sample ((2,25),836) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 26 3 11
private theorem check3_6 : sample.check ((3,11),596) entries=true := by
  apply check_from_cache sample ((3,11),596) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 26 3 12
private theorem check3_7 : sample.check ((3,12),672) entries=true := by
  apply check_from_cache sample ((3,12),672) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 26 3 13
private theorem check3_8 : sample.check ((3,13),754) entries=true := by
  apply check_from_cache sample ((3,13),754) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 26 3 14
private theorem check3_9 : sample.check ((3,14),820) entries=true := by
  apply check_from_cache sample ((3,14),820) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 26 3 15
private theorem check3_10 : sample.check ((3,15),889) entries=true := by
  apply check_from_cache sample ((3,15),889) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 26 3 16
private theorem check3_11 : sample.check ((3,16),940) entries=true := by
  apply check_from_cache sample ((3,16),940) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,20),1022) entries && (sample.check ((2,21),1014) entries && (sample.check ((2,22),999) entries && (sample.check ((2,23),960) entries && (sample.check ((2,24),911) entries && (sample.check ((2,25),836) entries && (sample.check ((3,11),596) entries && (sample.check ((3,12),672) entries && (sample.check ((3,13),754) entries && (sample.check ((3,14),820) entries && (sample.check ((3,15),889) entries && (sample.check ((3,16),940) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N26
