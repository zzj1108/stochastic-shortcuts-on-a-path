import Appendix.RC37Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N37
open Cert
private def cols12_0 : List Nat := columnHints% 37 9 34
private theorem check12_0 : sample.check ((9,34),2876) entries=true := by
  apply check_from_cache sample ((9,34),2876) cols12_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_1 : List Nat := columnHints% 37 9 35
private theorem check12_1 : sample.check ((9,35),2734) entries=true := by
  apply check_from_cache sample ((9,35),2734) cols12_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check12_2 : sample.check ((9,36),2548) entries=true := by decide +kernel
private theorem check12_3 : sample.check ((10,22),2495) entries=true := by decide +kernel
private def cols12_4 : List Nat := columnHints% 37 10 23
private theorem check12_4 : sample.check ((10,23),2638) entries=true := by
  apply check_from_cache sample ((10,23),2638) cols12_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_5 : List Nat := columnHints% 37 10 24
private theorem check12_5 : sample.check ((10,24),2778) entries=true := by
  apply check_from_cache sample ((10,24),2778) cols12_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_6 : List Nat := columnHints% 37 10 25
private theorem check12_6 : sample.check ((10,25),2884) entries=true := by
  apply check_from_cache sample ((10,25),2884) cols12_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_7 : List Nat := columnHints% 37 10 26
private theorem check12_7 : sample.check ((10,26),2984) entries=true := by
  apply check_from_cache sample ((10,26),2984) cols12_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_8 : List Nat := columnHints% 37 10 27
private theorem check12_8 : sample.check ((10,27),3048) entries=true := by
  apply check_from_cache sample ((10,27),3048) cols12_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_9 : List Nat := columnHints% 37 10 28
private theorem check12_9 : sample.check ((10,28),3103) entries=true := by
  apply check_from_cache sample ((10,28),3103) cols12_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_10 : List Nat := columnHints% 37 10 29
private theorem check12_10 : sample.check ((10,29),3120) entries=true := by
  apply check_from_cache sample ((10,29),3120) cols12_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols12_11 : List Nat := columnHints% 37 10 30
private theorem check12_11 : sample.check ((10,30),3125) entries=true := by
  apply check_from_cache sample ((10,30),3125) cols12_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block12 : group12.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,34),2876) entries && (sample.check ((9,35),2734) entries && (sample.check ((9,36),2548) entries && (sample.check ((10,22),2495) entries && (sample.check ((10,23),2638) entries && (sample.check ((10,24),2778) entries && (sample.check ((10,25),2884) entries && (sample.check ((10,26),2984) entries && (sample.check ((10,27),3048) entries && (sample.check ((10,28),3103) entries && (sample.check ((10,29),3120) entries && (sample.check ((10,30),3125) entries && (true)))))))))))))=true
  simp only [check12_0,check12_1,check12_2,check12_3,check12_4,check12_5,check12_6,check12_7,check12_8,check12_9,check12_10,check12_11,Bool.true_and]
end Shortcuts.Appendix.N37
