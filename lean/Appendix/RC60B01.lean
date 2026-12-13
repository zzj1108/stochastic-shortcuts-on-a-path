import Appendix.RC60Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N60
open Cert
private def cols1_0 : List Nat := columnHints% 60 4 44
private theorem check1_0 : sample.check ((4,44),12810) entries=true := by
  apply check_from_cache sample ((4,44),12810) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 60 4 45
private theorem check1_1 : sample.check ((4,45),12880) entries=true := by
  apply check_from_cache sample ((4,45),12880) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 60 4 46
private theorem check1_2 : sample.check ((4,46),12940) entries=true := by
  apply check_from_cache sample ((4,46),12940) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 60 4 47
private theorem check1_3 : sample.check ((4,47),12950) entries=true := by
  apply check_from_cache sample ((4,47),12950) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 60 4 48
private theorem check1_4 : sample.check ((4,48),12947) entries=true := by
  apply check_from_cache sample ((4,48),12947) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 60 4 49
private theorem check1_5 : sample.check ((4,49),12892) entries=true := by
  apply check_from_cache sample ((4,49),12892) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 60 4 50
private theorem check1_6 : sample.check ((4,50),12821) entries=true := by
  apply check_from_cache sample ((4,50),12821) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 60 4 51
private theorem check1_7 : sample.check ((4,51),12696) entries=true := by
  apply check_from_cache sample ((4,51),12696) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 60 4 52
private theorem check1_8 : sample.check ((4,52),12552) entries=true := by
  apply check_from_cache sample ((4,52),12552) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 60 4 53
private theorem check1_9 : sample.check ((4,53),12352) entries=true := by
  apply check_from_cache sample ((4,53),12352) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 60 5 40
private theorem check1_10 : sample.check ((5,40),12512) entries=true := by
  apply check_from_cache sample ((5,40),12512) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 60 5 41
private theorem check1_11 : sample.check ((5,41),12711) entries=true := by
  apply check_from_cache sample ((5,41),12711) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,44),12810) entries && (sample.check ((4,45),12880) entries && (sample.check ((4,46),12940) entries && (sample.check ((4,47),12950) entries && (sample.check ((4,48),12947) entries && (sample.check ((4,49),12892) entries && (sample.check ((4,50),12821) entries && (sample.check ((4,51),12696) entries && (sample.check ((4,52),12552) entries && (sample.check ((4,53),12352) entries && (sample.check ((5,40),12512) entries && (sample.check ((5,41),12711) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N60
