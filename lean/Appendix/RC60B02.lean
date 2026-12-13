import Appendix.RC60Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N60
open Cert
private def cols2_0 : List Nat := columnHints% 60 5 42
private theorem check2_0 : sample.check ((5,42),12864) entries=true := by
  apply check_from_cache sample ((5,42),12864) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 60 5 43
private theorem check2_1 : sample.check ((5,43),13011) entries=true := by
  apply check_from_cache sample ((5,43),13011) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 60 5 44
private theorem check2_2 : sample.check ((5,44),13110) entries=true := by
  apply check_from_cache sample ((5,44),13110) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 60 5 45
private theorem check2_3 : sample.check ((5,45),13200) entries=true := by
  apply check_from_cache sample ((5,45),13200) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 60 5 46
private theorem check2_4 : sample.check ((5,46),13240) entries=true := by
  apply check_from_cache sample ((5,46),13240) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 60 5 47
private theorem check2_5 : sample.check ((5,47),13268) entries=true := by
  apply check_from_cache sample ((5,47),13268) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 60 5 48
private theorem check2_6 : sample.check ((5,48),13244) entries=true := by
  apply check_from_cache sample ((5,48),13244) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 60 5 49
private theorem check2_7 : sample.check ((5,49),13205) entries=true := by
  apply check_from_cache sample ((5,49),13205) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 60 5 50
private theorem check2_8 : sample.check ((5,50),13112) entries=true := by
  apply check_from_cache sample ((5,50),13112) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 60 5 51
private theorem check2_9 : sample.check ((5,51),13001) entries=true := by
  apply check_from_cache sample ((5,51),13001) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 60 5 52
private theorem check2_10 : sample.check ((5,52),12834) entries=true := by
  apply check_from_cache sample ((5,52),12834) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 60 5 53
private theorem check2_11 : sample.check ((5,53),12646) entries=true := by
  apply check_from_cache sample ((5,53),12646) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,42),12864) entries && (sample.check ((5,43),13011) entries && (sample.check ((5,44),13110) entries && (sample.check ((5,45),13200) entries && (sample.check ((5,46),13240) entries && (sample.check ((5,47),13268) entries && (sample.check ((5,48),13244) entries && (sample.check ((5,49),13205) entries && (sample.check ((5,50),13112) entries && (sample.check ((5,51),13001) entries && (sample.check ((5,52),12834) entries && (sample.check ((5,53),12646) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N60
