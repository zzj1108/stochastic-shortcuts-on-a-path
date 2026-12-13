import Appendix.RC59Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N59
open Cert
private def cols10_0 : List Nat := columnHints% 59 10 40
private theorem check10_0 : sample.check ((10,40),12760) entries=true := by
  apply check_from_cache sample ((10,40),12760) cols10_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_1 : List Nat := columnHints% 59 10 41
private theorem check10_1 : sample.check ((10,41),12940) entries=true := by
  apply check_from_cache sample ((10,41),12940) cols10_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_2 : List Nat := columnHints% 59 10 42
private theorem check10_2 : sample.check ((10,42),13112) entries=true := by
  apply check_from_cache sample ((10,42),13112) cols10_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_3 : List Nat := columnHints% 59 10 43
private theorem check10_3 : sample.check ((10,43),13232) entries=true := by
  apply check_from_cache sample ((10,43),13232) cols10_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_4 : List Nat := columnHints% 59 10 44
private theorem check10_4 : sample.check ((10,44),13341) entries=true := by
  apply check_from_cache sample ((10,44),13341) cols10_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_5 : List Nat := columnHints% 59 10 45
private theorem check10_5 : sample.check ((10,45),13396) entries=true := by
  apply check_from_cache sample ((10,45),13396) cols10_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_6 : List Nat := columnHints% 59 10 46
private theorem check10_6 : sample.check ((10,46),13437) entries=true := by
  apply check_from_cache sample ((10,46),13437) cols10_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_7 : List Nat := columnHints% 59 10 47
private theorem check10_7 : sample.check ((10,47),13422) entries=true := by
  apply check_from_cache sample ((10,47),13422) cols10_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_8 : List Nat := columnHints% 59 10 48
private theorem check10_8 : sample.check ((10,48),13390) entries=true := by
  apply check_from_cache sample ((10,48),13390) cols10_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_9 : List Nat := columnHints% 59 10 49
private theorem check10_9 : sample.check ((10,49),13300) entries=true := by
  apply check_from_cache sample ((10,49),13300) cols10_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_10 : List Nat := columnHints% 59 10 50
private theorem check10_10 : sample.check ((10,50),13190) entries=true := by
  apply check_from_cache sample ((10,50),13190) cols10_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_11 : List Nat := columnHints% 59 10 51
private theorem check10_11 : sample.check ((10,51),13020) entries=true := by
  apply check_from_cache sample ((10,51),13020) cols10_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block10 : group10.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,40),12760) entries && (sample.check ((10,41),12940) entries && (sample.check ((10,42),13112) entries && (sample.check ((10,43),13232) entries && (sample.check ((10,44),13341) entries && (sample.check ((10,45),13396) entries && (sample.check ((10,46),13437) entries && (sample.check ((10,47),13422) entries && (sample.check ((10,48),13390) entries && (sample.check ((10,49),13300) entries && (sample.check ((10,50),13190) entries && (sample.check ((10,51),13020) entries && (true)))))))))))))=true
  simp only [check10_0,check10_1,check10_2,check10_3,check10_4,check10_5,check10_6,check10_7,check10_8,check10_9,check10_10,check10_11,Bool.true_and]
end Shortcuts.Appendix.N59
