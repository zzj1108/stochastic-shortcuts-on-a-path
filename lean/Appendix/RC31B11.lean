import Appendix.RC31Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N31
open Cert
private def cols11_0 : List Nat := columnHints% 31 9 26
private theorem check11_0 : sample.check ((9,26),1752) entries=true := by
  apply check_from_cache sample ((9,26),1752) cols11_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_1 : List Nat := columnHints% 31 9 27
private theorem check11_1 : sample.check ((9,27),1716) entries=true := by
  apply check_from_cache sample ((9,27),1716) cols11_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_2 : List Nat := columnHints% 31 9 28
private theorem check11_2 : sample.check ((9,28),1644) entries=true := by
  apply check_from_cache sample ((9,28),1644) cols11_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_3 : List Nat := columnHints% 31 9 29
private theorem check11_3 : sample.check ((9,29),1556) entries=true := by
  apply check_from_cache sample ((9,29),1556) cols11_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check11_4 : sample.check ((9,30),1430) entries=true := by decide +kernel
private theorem check11_5 : sample.check ((10,19),1340) entries=true := by decide +kernel
private theorem check11_6 : sample.check ((10,20),1455) entries=true := by decide +kernel
private def cols11_7 : List Nat := columnHints% 31 10 21
private theorem check11_7 : sample.check ((10,21),1540) entries=true := by
  apply check_from_cache sample ((10,21),1540) cols11_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_8 : List Nat := columnHints% 31 10 22
private theorem check11_8 : sample.check ((10,22),1619) entries=true := by
  apply check_from_cache sample ((10,22),1619) cols11_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_9 : List Nat := columnHints% 31 10 23
private theorem check11_9 : sample.check ((10,23),1666) entries=true := by
  apply check_from_cache sample ((10,23),1666) cols11_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_10 : List Nat := columnHints% 31 10 24
private theorem check11_10 : sample.check ((10,24),1704) entries=true := by
  apply check_from_cache sample ((10,24),1704) cols11_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_11 : List Nat := columnHints% 31 10 25
private theorem check11_11 : sample.check ((10,25),1708) entries=true := by
  apply check_from_cache sample ((10,25),1708) cols11_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block11 : group11.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,26),1752) entries && (sample.check ((9,27),1716) entries && (sample.check ((9,28),1644) entries && (sample.check ((9,29),1556) entries && (sample.check ((9,30),1430) entries && (sample.check ((10,19),1340) entries && (sample.check ((10,20),1455) entries && (sample.check ((10,21),1540) entries && (sample.check ((10,22),1619) entries && (sample.check ((10,23),1666) entries && (sample.check ((10,24),1704) entries && (sample.check ((10,25),1708) entries && (true)))))))))))))=true
  simp only [check11_0,check11_1,check11_2,check11_3,check11_4,check11_5,check11_6,check11_7,check11_8,check11_9,check11_10,check11_11,Bool.true_and]
end Shortcuts.Appendix.N31
