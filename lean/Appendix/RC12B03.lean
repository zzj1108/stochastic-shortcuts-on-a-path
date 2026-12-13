import Appendix.RC12Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N12
open Cert
private def cols3_0 : List Nat := columnHints% 12 4 8
private theorem check3_0 : sample.check ((4,8),69) entries=true := by
  apply check_from_cache sample ((4,8),69) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 12 4 9
private theorem check3_1 : sample.check ((4,9),76) entries=true := by
  apply check_from_cache sample ((4,9),76) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 12 4 10
private theorem check3_2 : sample.check ((4,10),79) entries=true := by
  apply check_from_cache sample ((4,10),79) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 12 4 11
private theorem check3_3 : sample.check ((4,11),68) entries=true := by
  apply check_from_cache sample ((4,11),68) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 12 5 7
private theorem check3_4 : sample.check ((5,7),30) entries=true := by
  apply check_from_cache sample ((5,7),30) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 12 5 8
private theorem check3_5 : sample.check ((5,8),48) entries=true := by
  apply check_from_cache sample ((5,8),48) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 12 5 9
private theorem check3_6 : sample.check ((5,9),63) entries=true := by
  apply check_from_cache sample ((5,9),63) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 12 5 10
private theorem check3_7 : sample.check ((5,10),64) entries=true := by
  apply check_from_cache sample ((5,10),64) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 12 5 11
private theorem check3_8 : sample.check ((5,11),59) entries=true := by
  apply check_from_cache sample ((5,11),59) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 12 6 8
private theorem check3_9 : sample.check ((6,8),28) entries=true := by
  apply check_from_cache sample ((6,8),28) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 12 6 9
private theorem check3_10 : sample.check ((6,9),42) entries=true := by
  apply check_from_cache sample ((6,9),42) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 12 6 10
private theorem check3_11 : sample.check ((6,10),51) entries=true := by
  apply check_from_cache sample ((6,10),51) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,8),69) entries && (sample.check ((4,9),76) entries && (sample.check ((4,10),79) entries && (sample.check ((4,11),68) entries && (sample.check ((5,7),30) entries && (sample.check ((5,8),48) entries && (sample.check ((5,9),63) entries && (sample.check ((5,10),64) entries && (sample.check ((5,11),59) entries && (sample.check ((6,8),28) entries && (sample.check ((6,9),42) entries && (sample.check ((6,10),51) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N12
