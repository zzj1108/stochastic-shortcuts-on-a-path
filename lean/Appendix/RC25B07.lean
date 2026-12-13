import Appendix.RC25Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N25
open Cert
private def cols7_0 : List Nat := columnHints% 25 6 19
private theorem check7_0 : sample.check ((6,19),934) entries=true := by
  apply check_from_cache sample ((6,19),934) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 25 6 20
private theorem check7_1 : sample.check ((6,20),942) entries=true := by
  apply check_from_cache sample ((6,20),942) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 25 6 21
private theorem check7_2 : sample.check ((6,21),924) entries=true := by
  apply check_from_cache sample ((6,21),924) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 25 6 22
private theorem check7_3 : sample.check ((6,22),896) entries=true := by
  apply check_from_cache sample ((6,22),896) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 25 6 23
private theorem check7_4 : sample.check ((6,23),840) entries=true := by
  apply check_from_cache sample ((6,23),840) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 25 6 24
private theorem check7_5 : sample.check ((6,24),771) entries=true := by
  apply check_from_cache sample ((6,24),771) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check7_6 : sample.check ((7,13),561) entries=true := by decide +kernel
private def cols7_7 : List Nat := columnHints% 25 7 14
private theorem check7_7 : sample.check ((7,14),644) entries=true := by
  apply check_from_cache sample ((7,14),644) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 25 7 15
private theorem check7_8 : sample.check ((7,15),727) entries=true := by
  apply check_from_cache sample ((7,15),727) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 25 7 16
private theorem check7_9 : sample.check ((7,16),788) entries=true := by
  apply check_from_cache sample ((7,16),788) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 25 7 17
private theorem check7_10 : sample.check ((7,17),846) entries=true := by
  apply check_from_cache sample ((7,17),846) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 25 7 18
private theorem check7_11 : sample.check ((7,18),880) entries=true := by
  apply check_from_cache sample ((7,18),880) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,19),934) entries && (sample.check ((6,20),942) entries && (sample.check ((6,21),924) entries && (sample.check ((6,22),896) entries && (sample.check ((6,23),840) entries && (sample.check ((6,24),771) entries && (sample.check ((7,13),561) entries && (sample.check ((7,14),644) entries && (sample.check ((7,15),727) entries && (sample.check ((7,16),788) entries && (sample.check ((7,17),846) entries && (sample.check ((7,18),880) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N25
