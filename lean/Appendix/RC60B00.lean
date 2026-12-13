import Appendix.RC60Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N60
open Cert
private def cols0_0 : List Nat := columnHints% 60 3 43
private theorem check0_0 : sample.check ((3,43),12342) entries=true := by
  apply check_from_cache sample ((3,43),12342) cols0_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_1 : List Nat := columnHints% 60 3 44
private theorem check0_1 : sample.check ((3,44),12440) entries=true := by
  apply check_from_cache sample ((3,44),12440) cols0_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_2 : List Nat := columnHints% 60 3 45
private theorem check0_2 : sample.check ((3,45),12530) entries=true := by
  apply check_from_cache sample ((3,45),12530) cols0_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_3 : List Nat := columnHints% 60 3 46
private theorem check0_3 : sample.check ((3,46),12572) entries=true := by
  apply check_from_cache sample ((3,46),12572) cols0_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_4 : List Nat := columnHints% 60 3 47
private theorem check0_4 : sample.check ((3,47),12603) entries=true := by
  apply check_from_cache sample ((3,47),12603) cols0_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_5 : List Nat := columnHints% 60 3 48
private theorem check0_5 : sample.check ((3,48),12584) entries=true := by
  apply check_from_cache sample ((3,48),12584) cols0_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_6 : List Nat := columnHints% 60 3 49
private theorem check0_6 : sample.check ((3,49),12551) entries=true := by
  apply check_from_cache sample ((3,49),12551) cols0_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_7 : List Nat := columnHints% 60 3 50
private theorem check0_7 : sample.check ((3,50),12466) entries=true := by
  apply check_from_cache sample ((3,50),12466) cols0_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_8 : List Nat := columnHints% 60 3 51
private theorem check0_8 : sample.check ((3,51),12364) entries=true := by
  apply check_from_cache sample ((3,51),12364) cols0_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_9 : List Nat := columnHints% 60 4 41
private theorem check0_9 : sample.check ((4,41),12396) entries=true := by
  apply check_from_cache sample ((4,41),12396) cols0_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_10 : List Nat := columnHints% 60 4 42
private theorem check0_10 : sample.check ((4,42),12567) entries=true := by
  apply check_from_cache sample ((4,42),12567) cols0_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_11 : List Nat := columnHints% 60 4 43
private theorem check0_11 : sample.check ((4,43),12692) entries=true := by
  apply check_from_cache sample ((4,43),12692) cols0_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block0 : group0.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,43),12342) entries && (sample.check ((3,44),12440) entries && (sample.check ((3,45),12530) entries && (sample.check ((3,46),12572) entries && (sample.check ((3,47),12603) entries && (sample.check ((3,48),12584) entries && (sample.check ((3,49),12551) entries && (sample.check ((3,50),12466) entries && (sample.check ((3,51),12364) entries && (sample.check ((4,41),12396) entries && (sample.check ((4,42),12567) entries && (sample.check ((4,43),12692) entries && (true)))))))))))))=true
  simp only [check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,Bool.true_and]
end Shortcuts.Appendix.N60
