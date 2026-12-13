import Appendix.RC57Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N57
open Cert
private def cols2_0 : List Nat := columnHints% 57 4 46
private theorem check2_0 : sample.check ((4,46),11125) entries=true := by
  apply check_from_cache sample ((4,46),11125) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 57 4 47
private theorem check2_1 : sample.check ((4,47),11060) entries=true := by
  apply check_from_cache sample ((4,47),11060) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 57 4 48
private theorem check2_2 : sample.check ((4,48),10979) entries=true := by
  apply check_from_cache sample ((4,48),10979) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 57 4 49
private theorem check2_3 : sample.check ((4,49),10846) entries=true := by
  apply check_from_cache sample ((4,49),10846) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 57 4 50
private theorem check2_4 : sample.check ((4,50),10694) entries=true := by
  apply check_from_cache sample ((4,50),10694) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 57 4 51
private theorem check2_5 : sample.check ((4,51),10488) entries=true := by
  apply check_from_cache sample ((4,51),10488) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 57 5 37
private theorem check2_6 : sample.check ((5,37),10585) entries=true := by
  apply check_from_cache sample ((5,37),10585) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 57 5 38
private theorem check2_7 : sample.check ((5,38),10768) entries=true := by
  apply check_from_cache sample ((5,38),10768) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 57 5 39
private theorem check2_8 : sample.check ((5,39),10948) entries=true := by
  apply check_from_cache sample ((5,39),10948) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 57 5 40
private theorem check2_9 : sample.check ((5,40),11084) entries=true := by
  apply check_from_cache sample ((5,40),11084) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 57 5 41
private theorem check2_10 : sample.check ((5,41),11214) entries=true := by
  apply check_from_cache sample ((5,41),11214) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 57 5 42
private theorem check2_11 : sample.check ((5,42),11298) entries=true := by
  apply check_from_cache sample ((5,42),11298) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,46),11125) entries && (sample.check ((4,47),11060) entries && (sample.check ((4,48),10979) entries && (sample.check ((4,49),10846) entries && (sample.check ((4,50),10694) entries && (sample.check ((4,51),10488) entries && (sample.check ((5,37),10585) entries && (sample.check ((5,38),10768) entries && (sample.check ((5,39),10948) entries && (sample.check ((5,40),11084) entries && (sample.check ((5,41),11214) entries && (sample.check ((5,42),11298) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N57
