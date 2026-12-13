import Appendix.RC33Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N33
open Cert
private def cols7_0 : List Nat := columnHints% 33 5 32
private theorem check7_0 : sample.check ((5,32),1820) entries=true := by
  apply check_from_cache sample ((5,32),1820) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 33 6 18
private theorem check7_1 : sample.check ((6,18),1735) entries=true := by
  apply check_from_cache sample ((6,18),1735) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 33 6 19
private theorem check7_2 : sample.check ((6,19),1846) entries=true := by
  apply check_from_cache sample ((6,19),1846) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 33 6 20
private theorem check7_3 : sample.check ((6,20),1958) entries=true := by
  apply check_from_cache sample ((6,20),1958) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 33 6 21
private theorem check7_4 : sample.check ((6,21),2044) entries=true := by
  apply check_from_cache sample ((6,21),2044) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 33 6 22
private theorem check7_5 : sample.check ((6,22),2128) entries=true := by
  apply check_from_cache sample ((6,22),2128) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_6 : List Nat := columnHints% 33 6 23
private theorem check7_6 : sample.check ((6,23),2184) entries=true := by
  apply check_from_cache sample ((6,23),2184) cols7_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_7 : List Nat := columnHints% 33 6 24
private theorem check7_7 : sample.check ((6,24),2235) entries=true := by
  apply check_from_cache sample ((6,24),2235) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 33 6 25
private theorem check7_8 : sample.check ((6,25),2256) entries=true := by
  apply check_from_cache sample ((6,25),2256) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 33 6 26
private theorem check7_9 : sample.check ((6,26),2269) entries=true := by
  apply check_from_cache sample ((6,26),2269) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 33 6 27
private theorem check7_10 : sample.check ((6,27),2250) entries=true := by
  apply check_from_cache sample ((6,27),2250) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 33 6 28
private theorem check7_11 : sample.check ((6,28),2220) entries=true := by
  apply check_from_cache sample ((6,28),2220) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,32),1820) entries && (sample.check ((6,18),1735) entries && (sample.check ((6,19),1846) entries && (sample.check ((6,20),1958) entries && (sample.check ((6,21),2044) entries && (sample.check ((6,22),2128) entries && (sample.check ((6,23),2184) entries && (sample.check ((6,24),2235) entries && (sample.check ((6,25),2256) entries && (sample.check ((6,26),2269) entries && (sample.check ((6,27),2250) entries && (sample.check ((6,28),2220) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N33
