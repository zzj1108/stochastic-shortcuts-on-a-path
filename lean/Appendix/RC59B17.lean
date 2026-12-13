import Appendix.RC59Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N59
open Cert
private def cols17_0 : List Nat := columnHints% 59 14 46
private theorem check17_0 : sample.check ((14,46),13360) entries=true := by
  apply check_from_cache sample ((14,46),13360) cols17_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_1 : List Nat := columnHints% 59 14 47
private theorem check17_1 : sample.check ((14,47),13360) entries=true := by
  apply check_from_cache sample ((14,47),13360) cols17_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_2 : List Nat := columnHints% 59 14 48
private theorem check17_2 : sample.check ((14,48),13341) entries=true := by
  apply check_from_cache sample ((14,48),13341) cols17_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_3 : List Nat := columnHints% 59 14 49
private theorem check17_3 : sample.check ((14,49),13260) entries=true := by
  apply check_from_cache sample ((14,49),13260) cols17_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_4 : List Nat := columnHints% 59 14 50
private theorem check17_4 : sample.check ((14,50),13157) entries=true := by
  apply check_from_cache sample ((14,50),13157) cols17_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_5 : List Nat := columnHints% 59 14 51
private theorem check17_5 : sample.check ((14,51),12990) entries=true := by
  apply check_from_cache sample ((14,51),12990) cols17_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_6 : List Nat := columnHints% 59 14 52
private theorem check17_6 : sample.check ((14,52),12798) entries=true := by
  apply check_from_cache sample ((14,52),12798) cols17_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_7 : List Nat := columnHints% 59 14 53
private theorem check17_7 : sample.check ((14,53),12540) entries=true := by
  apply check_from_cache sample ((14,53),12540) cols17_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_8 : List Nat := columnHints% 59 14 54
private theorem check17_8 : sample.check ((14,54),12254) entries=true := by
  apply check_from_cache sample ((14,54),12254) cols17_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_9 : List Nat := columnHints% 59 14 55
private theorem check17_9 : sample.check ((14,55),11900) entries=true := by
  apply check_from_cache sample ((14,55),11900) cols17_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check17_10 : sample.check ((15,38),11792) entries=true := by decide +kernel
private def cols17_11 : List Nat := columnHints% 59 15 39
private theorem check17_11 : sample.check ((15,39),12101) entries=true := by
  apply check_from_cache sample ((15,39),12101) cols17_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block17 : group17.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((14,46),13360) entries && (sample.check ((14,47),13360) entries && (sample.check ((14,48),13341) entries && (sample.check ((14,49),13260) entries && (sample.check ((14,50),13157) entries && (sample.check ((14,51),12990) entries && (sample.check ((14,52),12798) entries && (sample.check ((14,53),12540) entries && (sample.check ((14,54),12254) entries && (sample.check ((14,55),11900) entries && (sample.check ((15,38),11792) entries && (sample.check ((15,39),12101) entries && (true)))))))))))))=true
  simp only [check17_0,check17_1,check17_2,check17_3,check17_4,check17_5,check17_6,check17_7,check17_8,check17_9,check17_10,check17_11,Bool.true_and]
end Shortcuts.Appendix.N59
