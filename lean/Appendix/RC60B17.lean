import Appendix.RC60Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N60
open Cert
private def cols17_0 : List Nat := columnHints% 60 14 51
private theorem check17_0 : sample.check ((14,51),13836) entries=true := by
  apply check_from_cache sample ((14,51),13836) cols17_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_1 : List Nat := columnHints% 60 14 52
private theorem check17_1 : sample.check ((14,52),13677) entries=true := by
  apply check_from_cache sample ((14,52),13677) cols17_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_2 : List Nat := columnHints% 60 14 53
private theorem check17_2 : sample.check ((14,53),13452) entries=true := by
  apply check_from_cache sample ((14,53),13452) cols17_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_3 : List Nat := columnHints% 60 14 54
private theorem check17_3 : sample.check ((14,54),13200) entries=true := by
  apply check_from_cache sample ((14,54),13200) cols17_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_4 : List Nat := columnHints% 60 14 55
private theorem check17_4 : sample.check ((14,55),12880) entries=true := by
  apply check_from_cache sample ((14,55),12880) cols17_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_5 : List Nat := columnHints% 60 14 56
private theorem check17_5 : sample.check ((14,56),12530) entries=true := by
  apply check_from_cache sample ((14,56),12530) cols17_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_6 : List Nat := columnHints% 60 15 39
private theorem check17_6 : sample.check ((15,39),12590) entries=true := by
  apply check_from_cache sample ((15,39),12590) cols17_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_7 : List Nat := columnHints% 60 15 40
private theorem check17_7 : sample.check ((15,40),12872) entries=true := by
  apply check_from_cache sample ((15,40),12872) cols17_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_8 : List Nat := columnHints% 60 15 41
private theorem check17_8 : sample.check ((15,41),13146) entries=true := by
  apply check_from_cache sample ((15,41),13146) cols17_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_9 : List Nat := columnHints% 60 15 42
private theorem check17_9 : sample.check ((15,42),13364) entries=true := by
  apply check_from_cache sample ((15,42),13364) cols17_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_10 : List Nat := columnHints% 60 15 43
private theorem check17_10 : sample.check ((15,43),13571) entries=true := by
  apply check_from_cache sample ((15,43),13571) cols17_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_11 : List Nat := columnHints% 60 15 44
private theorem check17_11 : sample.check ((15,44),13720) entries=true := by
  apply check_from_cache sample ((15,44),13720) cols17_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block17 : group17.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((14,51),13836) entries && (sample.check ((14,52),13677) entries && (sample.check ((14,53),13452) entries && (sample.check ((14,54),13200) entries && (sample.check ((14,55),12880) entries && (sample.check ((14,56),12530) entries && (sample.check ((15,39),12590) entries && (sample.check ((15,40),12872) entries && (sample.check ((15,41),13146) entries && (sample.check ((15,42),13364) entries && (sample.check ((15,43),13571) entries && (sample.check ((15,44),13720) entries && (true)))))))))))))=true
  simp only [check17_0,check17_1,check17_2,check17_3,check17_4,check17_5,check17_6,check17_7,check17_8,check17_9,check17_10,check17_11,Bool.true_and]
end Shortcuts.Appendix.N60
