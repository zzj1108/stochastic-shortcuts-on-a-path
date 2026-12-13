import Appendix.RC60Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N60
open Cert
private def cols15_0 : List Nat := columnHints% 60 13 46
private theorem check15_0 : sample.check ((13,46),14112) entries=true := by
  apply check_from_cache sample ((13,46),14112) cols15_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_1 : List Nat := columnHints% 60 13 47
private theorem check15_1 : sample.check ((13,47),14158) entries=true := by
  apply check_from_cache sample ((13,47),14158) cols15_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_2 : List Nat := columnHints% 60 13 48
private theorem check15_2 : sample.check ((13,48),14144) entries=true := by
  apply check_from_cache sample ((13,48),14144) cols15_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_3 : List Nat := columnHints% 60 13 49
private theorem check15_3 : sample.check ((13,49),14111) entries=true := by
  apply check_from_cache sample ((13,49),14111) cols15_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_4 : List Nat := columnHints% 60 13 50
private theorem check15_4 : sample.check ((13,50),14016) entries=true := by
  apply check_from_cache sample ((13,50),14016) cols15_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_5 : List Nat := columnHints% 60 13 51
private theorem check15_5 : sample.check ((13,51),13899) entries=true := by
  apply check_from_cache sample ((13,51),13899) cols15_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_6 : List Nat := columnHints% 60 13 52
private theorem check15_6 : sample.check ((13,52),13718) entries=true := by
  apply check_from_cache sample ((13,52),13718) cols15_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_7 : List Nat := columnHints% 60 13 53
private theorem check15_7 : sample.check ((13,53),13512) entries=true := by
  apply check_from_cache sample ((13,53),13512) cols15_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_8 : List Nat := columnHints% 60 13 54
private theorem check15_8 : sample.check ((13,54),13240) entries=true := by
  apply check_from_cache sample ((13,54),13240) cols15_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_9 : List Nat := columnHints% 60 13 55
private theorem check15_9 : sample.check ((13,55),12940) entries=true := by
  apply check_from_cache sample ((13,55),12940) cols15_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_10 : List Nat := columnHints% 60 13 56
private theorem check15_10 : sample.check ((13,56),12572) entries=true := by
  apply check_from_cache sample ((13,56),12572) cols15_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_11 : List Nat := columnHints% 60 14 38
private theorem check15_11 : sample.check ((14,38),12452) entries=true := by
  apply check_from_cache sample ((14,38),12452) cols15_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block15 : group15.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,46),14112) entries && (sample.check ((13,47),14158) entries && (sample.check ((13,48),14144) entries && (sample.check ((13,49),14111) entries && (sample.check ((13,50),14016) entries && (sample.check ((13,51),13899) entries && (sample.check ((13,52),13718) entries && (sample.check ((13,53),13512) entries && (sample.check ((13,54),13240) entries && (sample.check ((13,55),12940) entries && (sample.check ((13,56),12572) entries && (sample.check ((14,38),12452) entries && (true)))))))))))))=true
  simp only [check15_0,check15_1,check15_2,check15_3,check15_4,check15_5,check15_6,check15_7,check15_8,check15_9,check15_10,check15_11,Bool.true_and]
end Shortcuts.Appendix.N60
