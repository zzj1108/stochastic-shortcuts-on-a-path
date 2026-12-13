import Appendix.RC59Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N59
open Cert
private def cols20_0 : List Nat := columnHints% 59 16 47
private theorem check20_0 : sample.check ((16,47),13120) entries=true := by
  apply check_from_cache sample ((16,47),13120) cols20_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_1 : List Nat := columnHints% 59 16 48
private theorem check20_1 : sample.check ((16,48),13112) entries=true := by
  apply check_from_cache sample ((16,48),13112) cols20_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_2 : List Nat := columnHints% 59 16 49
private theorem check20_2 : sample.check ((16,49),13040) entries=true := by
  apply check_from_cache sample ((16,49),13040) cols20_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_3 : List Nat := columnHints% 59 16 50
private theorem check20_3 : sample.check ((16,50),12945) entries=true := by
  apply check_from_cache sample ((16,50),12945) cols20_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_4 : List Nat := columnHints% 59 16 51
private theorem check20_4 : sample.check ((16,51),12784) entries=true := by
  apply check_from_cache sample ((16,51),12784) cols20_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_5 : List Nat := columnHints% 59 16 52
private theorem check20_5 : sample.check ((16,52),12597) entries=true := by
  apply check_from_cache sample ((16,52),12597) cols20_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols20_6 : List Nat := columnHints% 59 16 53
private theorem check20_6 : sample.check ((16,53),12342) entries=true := by
  apply check_from_cache sample ((16,53),12342) cols20_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check20_7 : sample.check ((16,54),12058) entries=true := by decide +kernel
private theorem check20_8 : sample.check ((16,55),11704) entries=true := by decide +kernel
private theorem check20_9 : sample.check ((17,39),11645) entries=true := by decide +kernel
private theorem check20_10 : sample.check ((17,40),11924) entries=true := by decide +kernel
private def cols20_11 : List Nat := columnHints% 59 17 41
private theorem check20_11 : sample.check ((17,41),12193) entries=true := by
  apply check_from_cache sample ((17,41),12193) cols20_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block20 : group20.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((16,47),13120) entries && (sample.check ((16,48),13112) entries && (sample.check ((16,49),13040) entries && (sample.check ((16,50),12945) entries && (sample.check ((16,51),12784) entries && (sample.check ((16,52),12597) entries && (sample.check ((16,53),12342) entries && (sample.check ((16,54),12058) entries && (sample.check ((16,55),11704) entries && (sample.check ((17,39),11645) entries && (sample.check ((17,40),11924) entries && (sample.check ((17,41),12193) entries && (true)))))))))))))=true
  simp only [check20_0,check20_1,check20_2,check20_3,check20_4,check20_5,check20_6,check20_7,check20_8,check20_9,check20_10,check20_11,Bool.true_and]
end Shortcuts.Appendix.N59
