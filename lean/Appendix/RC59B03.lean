import Appendix.RC59Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N59
open Cert
private def cols3_0 : List Nat := columnHints% 59 5 51
private theorem check3_0 : sample.check ((5,51),12247) entries=true := by
  apply check_from_cache sample ((5,51),12247) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 59 5 52
private theorem check3_1 : sample.check ((5,52),12052) entries=true := by
  apply check_from_cache sample ((5,52),12052) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 59 5 53
private theorem check3_2 : sample.check ((5,53),11835) entries=true := by
  apply check_from_cache sample ((5,53),11835) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 59 6 37
private theorem check3_3 : sample.check ((6,37),11620) entries=true := by
  apply check_from_cache sample ((6,37),11620) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 59 6 38
private theorem check3_4 : sample.check ((6,38),11872) entries=true := by
  apply check_from_cache sample ((6,38),11872) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 59 6 39
private theorem check3_5 : sample.check ((6,39),12080) entries=true := by
  apply check_from_cache sample ((6,39),12080) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 59 6 40
private theorem check3_6 : sample.check ((6,40),12285) entries=true := by
  apply check_from_cache sample ((6,40),12285) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 59 6 41
private theorem check3_7 : sample.check ((6,41),12444) entries=true := by
  apply check_from_cache sample ((6,41),12444) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 59 6 42
private theorem check3_8 : sample.check ((6,42),12597) entries=true := by
  apply check_from_cache sample ((6,42),12597) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 59 6 43
private theorem check3_9 : sample.check ((6,43),12702) entries=true := by
  apply check_from_cache sample ((6,43),12702) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 59 6 44
private theorem check3_10 : sample.check ((6,44),12798) entries=true := by
  apply check_from_cache sample ((6,44),12798) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 59 6 45
private theorem check3_11 : sample.check ((6,45),12844) entries=true := by
  apply check_from_cache sample ((6,45),12844) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,51),12247) entries && (sample.check ((5,52),12052) entries && (sample.check ((5,53),11835) entries && (sample.check ((6,37),11620) entries && (sample.check ((6,38),11872) entries && (sample.check ((6,39),12080) entries && (sample.check ((6,40),12285) entries && (sample.check ((6,41),12444) entries && (sample.check ((6,42),12597) entries && (sample.check ((6,43),12702) entries && (sample.check ((6,44),12798) entries && (sample.check ((6,45),12844) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N59
