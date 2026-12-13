import Appendix.RC60Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N60
open Cert
private def cols3_0 : List Nat := columnHints% 60 5 54
private theorem check3_0 : sample.check ((5,54),12400) entries=true := by
  apply check_from_cache sample ((5,54),12400) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 60 6 39
private theorem check3_1 : sample.check ((6,39),12544) entries=true := by
  apply check_from_cache sample ((6,39),12544) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 60 6 40
private theorem check3_2 : sample.check ((6,40),12772) entries=true := by
  apply check_from_cache sample ((6,40),12772) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 60 6 41
private theorem check3_3 : sample.check ((6,41),12954) entries=true := by
  apply check_from_cache sample ((6,41),12954) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 60 6 42
private theorem check3_4 : sample.check ((6,42),13131) entries=true := by
  apply check_from_cache sample ((6,42),13131) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 60 6 43
private theorem check3_5 : sample.check ((6,43),13260) entries=true := by
  apply check_from_cache sample ((6,43),13260) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 60 6 44
private theorem check3_6 : sample.check ((6,44),13381) entries=true := by
  apply check_from_cache sample ((6,44),13381) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 60 6 45
private theorem check3_7 : sample.check ((6,45),13452) entries=true := by
  apply check_from_cache sample ((6,45),13452) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 60 6 46
private theorem check3_8 : sample.check ((6,46),13512) entries=true := by
  apply check_from_cache sample ((6,46),13512) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 60 6 47
private theorem check3_9 : sample.check ((6,47),13520) entries=true := by
  apply check_from_cache sample ((6,47),13520) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 60 6 48
private theorem check3_10 : sample.check ((6,48),13514) entries=true := by
  apply check_from_cache sample ((6,48),13514) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 60 6 49
private theorem check3_11 : sample.check ((6,49),13454) entries=true := by
  apply check_from_cache sample ((6,49),13454) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,54),12400) entries && (sample.check ((6,39),12544) entries && (sample.check ((6,40),12772) entries && (sample.check ((6,41),12954) entries && (sample.check ((6,42),13131) entries && (sample.check ((6,43),13260) entries && (sample.check ((6,44),13381) entries && (sample.check ((6,45),13452) entries && (sample.check ((6,46),13512) entries && (sample.check ((6,47),13520) entries && (sample.check ((6,48),13514) entries && (sample.check ((6,49),13454) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N60
