import Appendix.RC17Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N17
open Cert
private def cols5_0 : List Nat := columnHints% 17 5 12
private theorem check5_0 : sample.check ((5,12),248) entries=true := by
  apply check_from_cache sample ((5,12),248) cols5_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_1 : List Nat := columnHints% 17 5 13
private theorem check5_1 : sample.check ((5,13),263) entries=true := by
  apply check_from_cache sample ((5,13),263) cols5_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_2 : List Nat := columnHints% 17 5 14
private theorem check5_2 : sample.check ((5,14),260) entries=true := by
  apply check_from_cache sample ((5,14),260) cols5_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_3 : List Nat := columnHints% 17 5 15
private theorem check5_3 : sample.check ((5,15),250) entries=true := by
  apply check_from_cache sample ((5,15),250) cols5_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_4 : List Nat := columnHints% 17 5 16
private theorem check5_4 : sample.check ((5,16),220) entries=true := by
  apply check_from_cache sample ((5,16),220) cols5_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check5_5 : sample.check ((6,9),112) entries=true := by decide +kernel
private def cols5_6 : List Nat := columnHints% 17 6 10
private theorem check5_6 : sample.check ((6,10),161) entries=true := by
  apply check_from_cache sample ((6,10),161) cols5_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_7 : List Nat := columnHints% 17 6 11
private theorem check5_7 : sample.check ((6,11),194) entries=true := by
  apply check_from_cache sample ((6,11),194) cols5_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_8 : List Nat := columnHints% 17 6 12
private theorem check5_8 : sample.check ((6,12),224) entries=true := by
  apply check_from_cache sample ((6,12),224) cols5_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_9 : List Nat := columnHints% 17 6 13
private theorem check5_9 : sample.check ((6,13),236) entries=true := by
  apply check_from_cache sample ((6,13),236) cols5_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_10 : List Nat := columnHints% 17 6 14
private theorem check5_10 : sample.check ((6,14),242) entries=true := by
  apply check_from_cache sample ((6,14),242) cols5_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_11 : List Nat := columnHints% 17 6 15
private theorem check5_11 : sample.check ((6,15),228) entries=true := by
  apply check_from_cache sample ((6,15),228) cols5_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,12),248) entries && (sample.check ((5,13),263) entries && (sample.check ((5,14),260) entries && (sample.check ((5,15),250) entries && (sample.check ((5,16),220) entries && (sample.check ((6,9),112) entries && (sample.check ((6,10),161) entries && (sample.check ((6,11),194) entries && (sample.check ((6,12),224) entries && (sample.check ((6,13),236) entries && (sample.check ((6,14),242) entries && (sample.check ((6,15),228) entries && (true)))))))))))))=true
  simp only [check5_0,check5_1,check5_2,check5_3,check5_4,check5_5,check5_6,check5_7,check5_8,check5_9,check5_10,check5_11,Bool.true_and]
end Shortcuts.Appendix.N17
