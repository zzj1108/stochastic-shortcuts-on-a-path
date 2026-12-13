import Appendix.RC34Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N34
open Cert
private def cols9_0 : List Nat := columnHints% 34 6 27
private theorem check9_0 : sample.check ((6,27),2480) entries=true := by
  apply check_from_cache sample ((6,27),2480) cols9_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_1 : List Nat := columnHints% 34 6 28
private theorem check9_1 : sample.check ((6,28),2467) entries=true := by
  apply check_from_cache sample ((6,28),2467) cols9_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_2 : List Nat := columnHints% 34 6 29
private theorem check9_2 : sample.check ((6,29),2420) entries=true := by
  apply check_from_cache sample ((6,29),2420) cols9_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_3 : List Nat := columnHints% 34 6 30
private theorem check9_3 : sample.check ((6,30),2360) entries=true := by
  apply check_from_cache sample ((6,30),2360) cols9_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_4 : List Nat := columnHints% 34 6 31
private theorem check9_4 : sample.check ((6,31),2264) entries=true := by
  apply check_from_cache sample ((6,31),2264) cols9_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_5 : List Nat := columnHints% 34 6 32
private theorem check9_5 : sample.check ((6,32),2152) entries=true := by
  apply check_from_cache sample ((6,32),2152) cols9_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_6 : List Nat := columnHints% 34 6 33
private theorem check9_6 : sample.check ((6,33),2002) entries=true := by
  apply check_from_cache sample ((6,33),2002) cols9_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_7 : List Nat := columnHints% 34 7 17
private theorem check9_7 : sample.check ((7,17),1638) entries=true := by
  apply check_from_cache sample ((7,17),1638) cols9_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_8 : List Nat := columnHints% 34 7 18
private theorem check9_8 : sample.check ((7,18),1780) entries=true := by
  apply check_from_cache sample ((7,18),1780) cols9_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_9 : List Nat := columnHints% 34 7 19
private theorem check9_9 : sample.check ((7,19),1925) entries=true := by
  apply check_from_cache sample ((7,19),1925) cols9_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_10 : List Nat := columnHints% 34 7 20
private theorem check9_10 : sample.check ((7,20),2044) entries=true := by
  apply check_from_cache sample ((7,20),2044) cols9_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_11 : List Nat := columnHints% 34 7 21
private theorem check9_11 : sample.check ((7,21),2163) entries=true := by
  apply check_from_cache sample ((7,21),2163) cols9_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block9 : group9.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,27),2480) entries && (sample.check ((6,28),2467) entries && (sample.check ((6,29),2420) entries && (sample.check ((6,30),2360) entries && (sample.check ((6,31),2264) entries && (sample.check ((6,32),2152) entries && (sample.check ((6,33),2002) entries && (sample.check ((7,17),1638) entries && (sample.check ((7,18),1780) entries && (sample.check ((7,19),1925) entries && (sample.check ((7,20),2044) entries && (sample.check ((7,21),2163) entries && (true)))))))))))))=true
  simp only [check9_0,check9_1,check9_2,check9_3,check9_4,check9_5,check9_6,check9_7,check9_8,check9_9,check9_10,check9_11,Bool.true_and]
end Shortcuts.Appendix.N34
