import Appendix.RC33Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N33
open Cert
private def cols9_0 : List Nat := columnHints% 33 7 26
private theorem check9_0 : sample.check ((7,26),2256) entries=true := by
  apply check_from_cache sample ((7,26),2256) cols9_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_1 : List Nat := columnHints% 33 7 27
private theorem check9_1 : sample.check ((7,27),2250) entries=true := by
  apply check_from_cache sample ((7,27),2250) cols9_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_2 : List Nat := columnHints% 33 7 28
private theorem check9_2 : sample.check ((7,28),2210) entries=true := by
  apply check_from_cache sample ((7,28),2210) cols9_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_3 : List Nat := columnHints% 33 7 29
private theorem check9_3 : sample.check ((7,29),2157) entries=true := by
  apply check_from_cache sample ((7,29),2157) cols9_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_4 : List Nat := columnHints% 33 7 30
private theorem check9_4 : sample.check ((7,30),2068) entries=true := by
  apply check_from_cache sample ((7,30),2068) cols9_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_5 : List Nat := columnHints% 33 7 31
private theorem check9_5 : sample.check ((7,31),1963) entries=true := by
  apply check_from_cache sample ((7,31),1963) cols9_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_6 : List Nat := columnHints% 33 7 32
private theorem check9_6 : sample.check ((7,32),1820) entries=true := by
  apply check_from_cache sample ((7,32),1820) cols9_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_7 : List Nat := columnHints% 33 8 19
private theorem check9_7 : sample.check ((8,19),1740) entries=true := by
  apply check_from_cache sample ((8,19),1740) cols9_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_8 : List Nat := columnHints% 33 8 20
private theorem check9_8 : sample.check ((8,20),1867) entries=true := by
  apply check_from_cache sample ((8,20),1867) cols9_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_9 : List Nat := columnHints% 33 8 21
private theorem check9_9 : sample.check ((8,21),1966) entries=true := by
  apply check_from_cache sample ((8,21),1966) cols9_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_10 : List Nat := columnHints% 33 8 22
private theorem check9_10 : sample.check ((8,22),2062) entries=true := by
  apply check_from_cache sample ((8,22),2062) cols9_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols9_11 : List Nat := columnHints% 33 8 23
private theorem check9_11 : sample.check ((8,23),2128) entries=true := by
  apply check_from_cache sample ((8,23),2128) cols9_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block9 : group9.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,26),2256) entries && (sample.check ((7,27),2250) entries && (sample.check ((7,28),2210) entries && (sample.check ((7,29),2157) entries && (sample.check ((7,30),2068) entries && (sample.check ((7,31),1963) entries && (sample.check ((7,32),1820) entries && (sample.check ((8,19),1740) entries && (sample.check ((8,20),1867) entries && (sample.check ((8,21),1966) entries && (sample.check ((8,22),2062) entries && (sample.check ((8,23),2128) entries && (true)))))))))))))=true
  simp only [check9_0,check9_1,check9_2,check9_3,check9_4,check9_5,check9_6,check9_7,check9_8,check9_9,check9_10,check9_11,Bool.true_and]
end Shortcuts.Appendix.N33
