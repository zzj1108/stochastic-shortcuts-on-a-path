import Appendix.RC34Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N34
open Cert
private def cols10_0 : List Nat := columnHints% 34 7 22
private theorem check10_0 : sample.check ((7,22),2254) entries=true := by
  apply check_from_cache sample ((7,22),2254) cols10_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_1 : List Nat := columnHints% 34 7 23
private theorem check10_1 : sample.check ((7,23),2342) entries=true := by
  apply check_from_cache sample ((7,23),2342) cols10_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_2 : List Nat := columnHints% 34 7 24
private theorem check10_2 : sample.check ((7,24),2400) entries=true := by
  apply check_from_cache sample ((7,24),2400) cols10_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_3 : List Nat := columnHints% 34 7 25
private theorem check10_3 : sample.check ((7,25),2452) entries=true := by
  apply check_from_cache sample ((7,25),2452) cols10_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_4 : List Nat := columnHints% 34 7 26
private theorem check10_4 : sample.check ((7,26),2472) entries=true := by
  apply check_from_cache sample ((7,26),2472) cols10_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_5 : List Nat := columnHints% 34 7 27
private theorem check10_5 : sample.check ((7,27),2483) entries=true := by
  apply check_from_cache sample ((7,27),2483) cols10_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_6 : List Nat := columnHints% 34 7 28
private theorem check10_6 : sample.check ((7,28),2460) entries=true := by
  apply check_from_cache sample ((7,28),2460) cols10_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_7 : List Nat := columnHints% 34 7 29
private theorem check10_7 : sample.check ((7,29),2425) entries=true := by
  apply check_from_cache sample ((7,29),2425) cols10_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_8 : List Nat := columnHints% 34 7 30
private theorem check10_8 : sample.check ((7,30),2354) entries=true := by
  apply check_from_cache sample ((7,30),2354) cols10_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_9 : List Nat := columnHints% 34 7 31
private theorem check10_9 : sample.check ((7,31),2268) entries=true := by
  apply check_from_cache sample ((7,31),2268) cols10_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_10 : List Nat := columnHints% 34 7 32
private theorem check10_10 : sample.check ((7,32),2144) entries=true := by
  apply check_from_cache sample ((7,32),2144) cols10_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_11 : List Nat := columnHints% 34 7 33
private theorem check10_11 : sample.check ((7,33),2002) entries=true := by
  apply check_from_cache sample ((7,33),2002) cols10_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block10 : group10.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,22),2254) entries && (sample.check ((7,23),2342) entries && (sample.check ((7,24),2400) entries && (sample.check ((7,25),2452) entries && (sample.check ((7,26),2472) entries && (sample.check ((7,27),2483) entries && (sample.check ((7,28),2460) entries && (sample.check ((7,29),2425) entries && (sample.check ((7,30),2354) entries && (sample.check ((7,31),2268) entries && (sample.check ((7,32),2144) entries && (sample.check ((7,33),2002) entries && (true)))))))))))))=true
  simp only [check10_0,check10_1,check10_2,check10_3,check10_4,check10_5,check10_6,check10_7,check10_8,check10_9,check10_10,check10_11,Bool.true_and]
end Shortcuts.Appendix.N34
