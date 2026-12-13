import Appendix.RC59Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N59
open Cert
private def cols14_0 : List Nat := columnHints% 59 12 48
private theorem check14_0 : sample.check ((12,48),13437) entries=true := by
  apply check_from_cache sample ((12,48),13437) cols14_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_1 : List Nat := columnHints% 59 12 49
private theorem check14_1 : sample.check ((12,49),13350) entries=true := by
  apply check_from_cache sample ((12,49),13350) cols14_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_2 : List Nat := columnHints% 59 12 50
private theorem check14_2 : sample.check ((12,50),13242) entries=true := by
  apply check_from_cache sample ((12,50),13242) cols14_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_3 : List Nat := columnHints% 59 12 51
private theorem check14_3 : sample.check ((12,51),13072) entries=true := by
  apply check_from_cache sample ((12,51),13072) cols14_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_4 : List Nat := columnHints% 59 12 52
private theorem check14_4 : sample.check ((12,52),12878) entries=true := by
  apply check_from_cache sample ((12,52),12878) cols14_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_5 : List Nat := columnHints% 59 12 53
private theorem check14_5 : sample.check ((12,53),12620) entries=true := by
  apply check_from_cache sample ((12,53),12620) cols14_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_6 : List Nat := columnHints% 59 12 54
private theorem check14_6 : sample.check ((12,54),12335) entries=true := by
  apply check_from_cache sample ((12,54),12335) cols14_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_7 : List Nat := columnHints% 59 12 55
private theorem check14_7 : sample.check ((12,55),11984) entries=true := by
  apply check_from_cache sample ((12,55),11984) cols14_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_8 : List Nat := columnHints% 59 13 37
private theorem check14_8 : sample.check ((13,37),11825) entries=true := by
  apply check_from_cache sample ((13,37),11825) cols14_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_9 : List Nat := columnHints% 59 13 38
private theorem check14_9 : sample.check ((13,38),12116) entries=true := by
  apply check_from_cache sample ((13,38),12116) cols14_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_10 : List Nat := columnHints% 59 13 39
private theorem check14_10 : sample.check ((13,39),12402) entries=true := by
  apply check_from_cache sample ((13,39),12402) cols14_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols14_11 : List Nat := columnHints% 59 13 40
private theorem check14_11 : sample.check ((13,40),12636) entries=true := by
  apply check_from_cache sample ((13,40),12636) cols14_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block14 : group14.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,48),13437) entries && (sample.check ((12,49),13350) entries && (sample.check ((12,50),13242) entries && (sample.check ((12,51),13072) entries && (sample.check ((12,52),12878) entries && (sample.check ((12,53),12620) entries && (sample.check ((12,54),12335) entries && (sample.check ((12,55),11984) entries && (sample.check ((13,37),11825) entries && (sample.check ((13,38),12116) entries && (sample.check ((13,39),12402) entries && (sample.check ((13,40),12636) entries && (true)))))))))))))=true
  simp only [check14_0,check14_1,check14_2,check14_3,check14_4,check14_5,check14_6,check14_7,check14_8,check14_9,check14_10,check14_11,Bool.true_and]
end Shortcuts.Appendix.N59
