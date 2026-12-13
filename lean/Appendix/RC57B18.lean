import Appendix.RC57Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N57
open Cert
private def cols18_0 : List Nat := columnHints% 57 14 51
private theorem check18_0 : sample.check ((14,51),11298) entries=true := by
  apply check_from_cache sample ((14,51),11298) cols18_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_1 : List Nat := columnHints% 57 14 52
private theorem check18_1 : sample.check ((14,52),11040) entries=true := by
  apply check_from_cache sample ((14,52),11040) cols18_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_2 : List Nat := columnHints% 57 14 53
private theorem check18_2 : sample.check ((14,53),10716) entries=true := by
  apply check_from_cache sample ((14,53),10716) cols18_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check18_3 : sample.check ((15,37),10605) entries=true := by decide +kernel
private def cols18_4 : List Nat := columnHints% 57 15 38
private theorem check18_4 : sample.check ((15,38),10868) entries=true := by
  apply check_from_cache sample ((15,38),10868) cols18_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_5 : List Nat := columnHints% 57 15 39
private theorem check18_5 : sample.check ((15,39),11123) entries=true := by
  apply check_from_cache sample ((15,39),11123) cols18_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_6 : List Nat := columnHints% 57 15 40
private theorem check18_6 : sample.check ((15,40),11324) entries=true := by
  apply check_from_cache sample ((15,40),11324) cols18_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_7 : List Nat := columnHints% 57 15 41
private theorem check18_7 : sample.check ((15,41),11514) entries=true := by
  apply check_from_cache sample ((15,41),11514) cols18_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_8 : List Nat := columnHints% 57 15 42
private theorem check18_8 : sample.check ((15,42),11648) entries=true := by
  apply check_from_cache sample ((15,42),11648) cols18_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_9 : List Nat := columnHints% 57 15 43
private theorem check18_9 : sample.check ((15,43),11768) entries=true := by
  apply check_from_cache sample ((15,43),11768) cols18_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_10 : List Nat := columnHints% 57 15 44
private theorem check18_10 : sample.check ((15,44),11830) entries=true := by
  apply check_from_cache sample ((15,44),11830) cols18_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols18_11 : List Nat := columnHints% 57 15 45
private theorem check18_11 : sample.check ((15,45),11875) entries=true := by
  apply check_from_cache sample ((15,45),11875) cols18_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block18 : group18.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((14,51),11298) entries && (sample.check ((14,52),11040) entries && (sample.check ((14,53),10716) entries && (sample.check ((15,37),10605) entries && (sample.check ((15,38),10868) entries && (sample.check ((15,39),11123) entries && (sample.check ((15,40),11324) entries && (sample.check ((15,41),11514) entries && (sample.check ((15,42),11648) entries && (sample.check ((15,43),11768) entries && (sample.check ((15,44),11830) entries && (sample.check ((15,45),11875) entries && (true)))))))))))))=true
  simp only [check18_0,check18_1,check18_2,check18_3,check18_4,check18_5,check18_6,check18_7,check18_8,check18_9,check18_10,check18_11,Bool.true_and]
end Shortcuts.Appendix.N57
