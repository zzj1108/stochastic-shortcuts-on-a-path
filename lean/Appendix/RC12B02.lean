import Appendix.RC12Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N12
open Cert
private def cols2_0 : List Nat := columnHints% 12 2 9
private theorem check2_0 : sample.check ((2,9),92) entries=true := by
  apply check_from_cache sample ((2,9),92) cols2_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_1 : List Nat := columnHints% 12 2 10
private theorem check2_1 : sample.check ((2,10),92) entries=true := by
  apply check_from_cache sample ((2,10),92) cols2_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_2 : List Nat := columnHints% 12 2 11
private theorem check2_2 : sample.check ((2,11),80) entries=true := by
  apply check_from_cache sample ((2,11),80) cols2_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_3 : List Nat := columnHints% 12 3 5
private theorem check2_3 : sample.check ((3,5),28) entries=true := by
  apply check_from_cache sample ((3,5),28) cols2_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_4 : List Nat := columnHints% 12 3 6
private theorem check2_4 : sample.check ((3,6),48) entries=true := by
  apply check_from_cache sample ((3,6),48) cols2_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_5 : List Nat := columnHints% 12 3 7
private theorem check2_5 : sample.check ((3,7),69) entries=true := by
  apply check_from_cache sample ((3,7),69) cols2_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_6 : List Nat := columnHints% 12 3 8
private theorem check2_6 : sample.check ((3,8),80) entries=true := by
  apply check_from_cache sample ((3,8),80) cols2_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_7 : List Nat := columnHints% 12 3 9
private theorem check2_7 : sample.check ((3,9),89) entries=true := by
  apply check_from_cache sample ((3,9),89) cols2_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_8 : List Nat := columnHints% 12 3 10
private theorem check2_8 : sample.check ((3,10),86) entries=true := by
  apply check_from_cache sample ((3,10),86) cols2_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_9 : List Nat := columnHints% 12 3 11
private theorem check2_9 : sample.check ((3,11),78) entries=true := by
  apply check_from_cache sample ((3,11),78) cols2_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_10 : List Nat := columnHints% 12 4 6
private theorem check2_10 : sample.check ((4,6),30) entries=true := by
  apply check_from_cache sample ((4,6),30) cols2_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols2_11 : List Nat := columnHints% 12 4 7
private theorem check2_11 : sample.check ((4,7),50) entries=true := by
  apply check_from_cache sample ((4,7),50) cols2_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block2 : group2.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((2,9),92) entries && (sample.check ((2,10),92) entries && (sample.check ((2,11),80) entries && (sample.check ((3,5),28) entries && (sample.check ((3,6),48) entries && (sample.check ((3,7),69) entries && (sample.check ((3,8),80) entries && (sample.check ((3,9),89) entries && (sample.check ((3,10),86) entries && (sample.check ((3,11),78) entries && (sample.check ((4,6),30) entries && (sample.check ((4,7),50) entries && (true)))))))))))))=true
  simp only [check2_0,check2_1,check2_2,check2_3,check2_4,check2_5,check2_6,check2_7,check2_8,check2_9,check2_10,check2_11,Bool.true_and]
end Shortcuts.Appendix.N12
