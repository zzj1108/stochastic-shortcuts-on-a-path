import Appendix.RC08Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N8
open Cert
private def cols1_0 : List Nat := columnHints% 8 2 5
private theorem check1_0 : sample.check ((2,5),18) entries=true := by
  apply check_from_cache sample ((2,5),18) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 8 2 6
private theorem check1_1 : sample.check ((2,6),23) entries=true := by
  apply check_from_cache sample ((2,6),23) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 8 2 7
private theorem check1_2 : sample.check ((2,7),20) entries=true := by
  apply check_from_cache sample ((2,7),20) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 8 3 5
private theorem check1_3 : sample.check ((3,5),12) entries=true := by
  apply check_from_cache sample ((3,5),12) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 8 3 6
private theorem check1_4 : sample.check ((3,6),16) entries=true := by
  apply check_from_cache sample ((3,6),16) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 8 3 7
private theorem check1_5 : sample.check ((3,7),17) entries=true := by
  apply check_from_cache sample ((3,7),17) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 8 4 6
private theorem check1_6 : sample.check ((4,6),10) entries=true := by
  apply check_from_cache sample ((4,6),10) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 8 4 7
private theorem check1_7 : sample.check ((4,7),10) entries=true := by
  apply check_from_cache sample ((4,7),10) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check1_8 : sample.check ((5,7),6) entries=true := by decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,5),18) entries && (sample.check ((2,6),23) entries && (sample.check ((2,7),20) entries && (sample.check ((3,5),12) entries && (sample.check ((3,6),16) entries && (sample.check ((3,7),17) entries && (sample.check ((4,6),10) entries && (sample.check ((4,7),10) entries && (sample.check ((5,7),6) entries && (true))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,Bool.true_and]
end Shortcuts.Appendix.N8
