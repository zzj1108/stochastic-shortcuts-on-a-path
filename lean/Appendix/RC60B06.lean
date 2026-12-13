import Appendix.RC60Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N60
open Cert
private def cols6_0 : List Nat := columnHints% 60 8 37
private theorem check6_0 : sample.check ((8,37),12348) entries=true := by
  apply check_from_cache sample ((8,37),12348) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_1 : List Nat := columnHints% 60 8 38
private theorem check6_1 : sample.check ((8,38),12637) entries=true := by
  apply check_from_cache sample ((8,38),12637) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_2 : List Nat := columnHints% 60 8 39
private theorem check6_2 : sample.check ((8,39),12880) entries=true := by
  apply check_from_cache sample ((8,39),12880) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_3 : List Nat := columnHints% 60 8 40
private theorem check6_3 : sample.check ((8,40),13120) entries=true := by
  apply check_from_cache sample ((8,40),13120) cols6_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_4 : List Nat := columnHints% 60 8 41
private theorem check6_4 : sample.check ((8,41),13312) entries=true := by
  apply check_from_cache sample ((8,41),13312) cols6_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_5 : List Nat := columnHints% 60 8 42
private theorem check6_5 : sample.check ((8,42),13498) entries=true := by
  apply check_from_cache sample ((8,42),13498) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 60 8 43
private theorem check6_6 : sample.check ((8,43),13634) entries=true := by
  apply check_from_cache sample ((8,43),13634) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 60 8 44
private theorem check6_7 : sample.check ((8,44),13761) entries=true := by
  apply check_from_cache sample ((8,44),13761) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_8 : List Nat := columnHints% 60 8 45
private theorem check6_8 : sample.check ((8,45),13836) entries=true := by
  apply check_from_cache sample ((8,45),13836) cols6_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_9 : List Nat := columnHints% 60 8 46
private theorem check6_9 : sample.check ((8,46),13899) entries=true := by
  apply check_from_cache sample ((8,46),13899) cols6_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_10 : List Nat := columnHints% 60 8 47
private theorem check6_10 : sample.check ((8,47),13908) entries=true := by
  apply check_from_cache sample ((8,47),13908) cols6_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_11 : List Nat := columnHints% 60 8 48
private theorem check6_11 : sample.check ((8,48),13902) entries=true := by
  apply check_from_cache sample ((8,48),13902) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,37),12348) entries && (sample.check ((8,38),12637) entries && (sample.check ((8,39),12880) entries && (sample.check ((8,40),13120) entries && (sample.check ((8,41),13312) entries && (sample.check ((8,42),13498) entries && (sample.check ((8,43),13634) entries && (sample.check ((8,44),13761) entries && (sample.check ((8,45),13836) entries && (sample.check ((8,46),13899) entries && (sample.check ((8,47),13908) entries && (sample.check ((8,48),13902) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N60
