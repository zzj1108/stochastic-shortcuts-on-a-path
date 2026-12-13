import Appendix.RC26Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N26
open Cert
private def cols7_0 : List Nat := columnHints% 26 5 25
private theorem check7_0 : sample.check ((5,25),885) entries=true := by
  apply check_from_cache sample ((5,25),885) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 26 6 13
private theorem check7_1 : sample.check ((6,13),668) entries=true := by
  apply check_from_cache sample ((6,13),668) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 26 6 14
private theorem check7_2 : sample.check ((6,14),764) entries=true := by
  apply check_from_cache sample ((6,14),764) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 26 6 15
private theorem check7_3 : sample.check ((6,15),840) entries=true := by
  apply check_from_cache sample ((6,15),840) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 26 6 16
private theorem check7_4 : sample.check ((6,16),916) entries=true := by
  apply check_from_cache sample ((6,16),916) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 26 6 17
private theorem check7_5 : sample.check ((6,17),970) entries=true := by
  apply check_from_cache sample ((6,17),970) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_6 : List Nat := columnHints% 26 6 18
private theorem check7_6 : sample.check ((6,18),1021) entries=true := by
  apply check_from_cache sample ((6,18),1021) cols7_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_7 : List Nat := columnHints% 26 6 19
private theorem check7_7 : sample.check ((6,19),1048) entries=true := by
  apply check_from_cache sample ((6,19),1048) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 26 6 20
private theorem check7_8 : sample.check ((6,20),1069) entries=true := by
  apply check_from_cache sample ((6,20),1069) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 26 6 21
private theorem check7_9 : sample.check ((6,21),1064) entries=true := by
  apply check_from_cache sample ((6,21),1064) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 26 6 22
private theorem check7_10 : sample.check ((6,22),1050) entries=true := by
  apply check_from_cache sample ((6,22),1050) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 26 6 23
private theorem check7_11 : sample.check ((6,23),1008) entries=true := by
  apply check_from_cache sample ((6,23),1008) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,25),885) entries && (sample.check ((6,13),668) entries && (sample.check ((6,14),764) entries && (sample.check ((6,15),840) entries && (sample.check ((6,16),916) entries && (sample.check ((6,17),970) entries && (sample.check ((6,18),1021) entries && (sample.check ((6,19),1048) entries && (sample.check ((6,20),1069) entries && (sample.check ((6,21),1064) entries && (sample.check ((6,22),1050) entries && (sample.check ((6,23),1008) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N26
