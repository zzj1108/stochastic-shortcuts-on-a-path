import Appendix.RC35Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N35
open Cert
private def cols7_0 : List Nat := columnHints% 35 6 19
private theorem check7_0 : sample.check ((6,19),2074) entries=true := by
  apply check_from_cache sample ((6,19),2074) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 35 6 20
private theorem check7_1 : sample.check ((6,20),2212) entries=true := by
  apply check_from_cache sample ((6,20),2212) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 35 6 21
private theorem check7_2 : sample.check ((6,21),2324) entries=true := by
  apply check_from_cache sample ((6,21),2324) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 35 6 22
private theorem check7_3 : sample.check ((6,22),2436) entries=true := by
  apply check_from_cache sample ((6,22),2436) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 35 6 23
private theorem check7_4 : sample.check ((6,23),2520) entries=true := by
  apply check_from_cache sample ((6,23),2520) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 35 6 24
private theorem check7_5 : sample.check ((6,24),2601) entries=true := by
  apply check_from_cache sample ((6,24),2601) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_6 : List Nat := columnHints% 35 6 25
private theorem check7_6 : sample.check ((6,25),2652) entries=true := by
  apply check_from_cache sample ((6,25),2652) cols7_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_7 : List Nat := columnHints% 35 6 26
private theorem check7_7 : sample.check ((6,26),2697) entries=true := by
  apply check_from_cache sample ((6,26),2697) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 35 6 27
private theorem check7_8 : sample.check ((6,27),2710) entries=true := by
  apply check_from_cache sample ((6,27),2710) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 35 6 28
private theorem check7_9 : sample.check ((6,28),2714) entries=true := by
  apply check_from_cache sample ((6,28),2714) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 35 6 29
private theorem check7_10 : sample.check ((6,29),2684) entries=true := by
  apply check_from_cache sample ((6,29),2684) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 35 6 30
private theorem check7_11 : sample.check ((6,30),2642) entries=true := by
  apply check_from_cache sample ((6,30),2642) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,19),2074) entries && (sample.check ((6,20),2212) entries && (sample.check ((6,21),2324) entries && (sample.check ((6,22),2436) entries && (sample.check ((6,23),2520) entries && (sample.check ((6,24),2601) entries && (sample.check ((6,25),2652) entries && (sample.check ((6,26),2697) entries && (sample.check ((6,27),2710) entries && (sample.check ((6,28),2714) entries && (sample.check ((6,29),2684) entries && (sample.check ((6,30),2642) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N35
