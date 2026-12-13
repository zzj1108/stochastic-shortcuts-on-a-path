import Appendix.RC47Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N47
open Cert
private def cols3_0 : List Nat := columnHints% 47 4 32
private theorem check3_0 : sample.check ((4,32),6055) entries=true := by
  apply check_from_cache sample ((4,32),6055) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 47 4 33
private theorem check3_1 : sample.check ((4,33),6146) entries=true := by
  apply check_from_cache sample ((4,33),6146) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 47 4 34
private theorem check3_2 : sample.check ((4,34),6232) entries=true := by
  apply check_from_cache sample ((4,34),6232) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 47 4 35
private theorem check3_3 : sample.check ((4,35),6280) entries=true := by
  apply check_from_cache sample ((4,35),6280) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 47 4 36
private theorem check3_4 : sample.check ((4,36),6320) entries=true := by
  apply check_from_cache sample ((4,36),6320) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 47 4 37
private theorem check3_5 : sample.check ((4,37),6320) entries=true := by
  apply check_from_cache sample ((4,37),6320) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 47 4 38
private theorem check3_6 : sample.check ((4,38),6309) entries=true := by
  apply check_from_cache sample ((4,38),6309) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 47 4 39
private theorem check3_7 : sample.check ((4,39),6256) entries=true := by
  apply check_from_cache sample ((4,39),6256) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 47 4 40
private theorem check3_8 : sample.check ((4,40),6189) entries=true := by
  apply check_from_cache sample ((4,40),6189) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 47 4 41
private theorem check3_9 : sample.check ((4,41),6078) entries=true := by
  apply check_from_cache sample ((4,41),6078) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 47 4 42
private theorem check3_10 : sample.check ((4,42),5950) entries=true := by
  apply check_from_cache sample ((4,42),5950) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 47 4 43
private theorem check3_11 : sample.check ((4,43),5776) entries=true := by
  apply check_from_cache sample ((4,43),5776) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,32),6055) entries && (sample.check ((4,33),6146) entries && (sample.check ((4,34),6232) entries && (sample.check ((4,35),6280) entries && (sample.check ((4,36),6320) entries && (sample.check ((4,37),6320) entries && (sample.check ((4,38),6309) entries && (sample.check ((4,39),6256) entries && (sample.check ((4,40),6189) entries && (sample.check ((4,41),6078) entries && (sample.check ((4,42),5950) entries && (sample.check ((4,43),5776) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N47
