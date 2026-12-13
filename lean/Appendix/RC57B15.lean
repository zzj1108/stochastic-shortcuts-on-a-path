import Appendix.RC57Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N57
open Cert
private def cols15_0 : List Nat := columnHints% 57 12 53
private theorem check15_0 : sample.check ((12,53),10820) entries=true := by
  apply check_from_cache sample ((12,53),10820) cols15_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_1 : List Nat := columnHints% 57 12 54
private theorem check15_1 : sample.check ((12,54),10469) entries=true := by
  apply check_from_cache sample ((12,54),10469) cols15_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_2 : List Nat := columnHints% 57 13 36
private theorem check15_2 : sample.check ((13,36),10648) entries=true := by
  apply check_from_cache sample ((13,36),10648) cols15_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_3 : List Nat := columnHints% 57 13 37
private theorem check15_3 : sample.check ((13,37),10939) entries=true := by
  apply check_from_cache sample ((13,37),10939) cols15_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_4 : List Nat := columnHints% 57 13 38
private theorem check15_4 : sample.check ((13,38),11180) entries=true := by
  apply check_from_cache sample ((13,38),11180) cols15_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_5 : List Nat := columnHints% 57 13 39
private theorem check15_5 : sample.check ((13,39),11414) entries=true := by
  apply check_from_cache sample ((13,39),11414) cols15_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_6 : List Nat := columnHints% 57 13 40
private theorem check15_6 : sample.check ((13,40),11596) entries=true := by
  apply check_from_cache sample ((13,40),11596) cols15_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_7 : List Nat := columnHints% 57 13 41
private theorem check15_7 : sample.check ((13,41),11768) entries=true := by
  apply check_from_cache sample ((13,41),11768) cols15_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_8 : List Nat := columnHints% 57 13 42
private theorem check15_8 : sample.check ((13,42),11886) entries=true := by
  apply check_from_cache sample ((13,42),11886) cols15_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_9 : List Nat := columnHints% 57 13 43
private theorem check15_9 : sample.check ((13,43),11991) entries=true := by
  apply check_from_cache sample ((13,43),11991) cols15_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_10 : List Nat := columnHints% 57 13 44
private theorem check15_10 : sample.check ((13,44),12040) entries=true := by
  apply check_from_cache sample ((13,44),12040) cols15_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols15_11 : List Nat := columnHints% 57 13 45
private theorem check15_11 : sample.check ((13,45),12073) entries=true := by
  apply check_from_cache sample ((13,45),12073) cols15_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block15 : group15.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,53),10820) entries && (sample.check ((12,54),10469) entries && (sample.check ((13,36),10648) entries && (sample.check ((13,37),10939) entries && (sample.check ((13,38),11180) entries && (sample.check ((13,39),11414) entries && (sample.check ((13,40),11596) entries && (sample.check ((13,41),11768) entries && (sample.check ((13,42),11886) entries && (sample.check ((13,43),11991) entries && (sample.check ((13,44),12040) entries && (sample.check ((13,45),12073) entries && (true)))))))))))))=true
  simp only [check15_0,check15_1,check15_2,check15_3,check15_4,check15_5,check15_6,check15_7,check15_8,check15_9,check15_10,check15_11,Bool.true_and]
end Shortcuts.Appendix.N57
