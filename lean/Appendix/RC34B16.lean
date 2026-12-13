import Appendix.RC34Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N34
open Cert
private theorem check16_0 : sample.check ((12,21),1672) entries=true := by decide +kernel
private theorem check16_1 : sample.check ((12,22),1818) entries=true := by decide +kernel
private def cols16_2 : List Nat := columnHints% 34 12 23
private theorem check16_2 : sample.check ((12,23),1930) entries=true := by
  apply check_from_cache sample ((12,23),1930) cols16_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_3 : List Nat := columnHints% 34 12 24
private theorem check16_3 : sample.check ((12,24),2035) entries=true := by
  apply check_from_cache sample ((12,24),2035) cols16_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_4 : List Nat := columnHints% 34 12 25
private theorem check16_4 : sample.check ((12,25),2104) entries=true := by
  apply check_from_cache sample ((12,25),2104) cols16_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_5 : List Nat := columnHints% 34 12 26
private theorem check16_5 : sample.check ((12,26),2163) entries=true := by
  apply check_from_cache sample ((12,26),2163) cols16_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_6 : List Nat := columnHints% 34 12 27
private theorem check16_6 : sample.check ((12,27),2184) entries=true := by
  apply check_from_cache sample ((12,27),2184) cols16_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_7 : List Nat := columnHints% 34 12 28
private theorem check16_7 : sample.check ((12,28),2192) entries=true := by
  apply check_from_cache sample ((12,28),2192) cols16_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_8 : List Nat := columnHints% 34 12 29
private theorem check16_8 : sample.check ((12,29),2160) entries=true := by
  apply check_from_cache sample ((12,29),2160) cols16_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_9 : List Nat := columnHints% 34 12 30
private theorem check16_9 : sample.check ((12,30),2112) entries=true := by
  apply check_from_cache sample ((12,30),2112) cols16_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_10 : List Nat := columnHints% 34 12 31
private theorem check16_10 : sample.check ((12,31),2022) entries=true := by
  apply check_from_cache sample ((12,31),2022) cols16_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check16_11 : sample.check ((12,32),1913) entries=true := by decide +kernel
theorem block16 : group16.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,21),1672) entries && (sample.check ((12,22),1818) entries && (sample.check ((12,23),1930) entries && (sample.check ((12,24),2035) entries && (sample.check ((12,25),2104) entries && (sample.check ((12,26),2163) entries && (sample.check ((12,27),2184) entries && (sample.check ((12,28),2192) entries && (sample.check ((12,29),2160) entries && (sample.check ((12,30),2112) entries && (sample.check ((12,31),2022) entries && (sample.check ((12,32),1913) entries && (true)))))))))))))=true
  simp only [check16_0,check16_1,check16_2,check16_3,check16_4,check16_5,check16_6,check16_7,check16_8,check16_9,check16_10,check16_11,Bool.true_and]
end Shortcuts.Appendix.N34
