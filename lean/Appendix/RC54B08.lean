import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private def cols8_0 : List Nat := columnHints% 54 6 46
private theorem check8_0 : sample.check ((6,46),9708) entries=true := by
  apply check_from_cache sample ((6,46),9708) cols8_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_1 : List Nat := columnHints% 54 6 47
private theorem check8_1 : sample.check ((6,47),9560) entries=true := by
  apply check_from_cache sample ((6,47),9560) cols8_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_2 : List Nat := columnHints% 54 6 48
private theorem check8_2 : sample.check ((6,48),9392) entries=true := by
  apply check_from_cache sample ((6,48),9392) cols8_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_3 : List Nat := columnHints% 54 6 49
private theorem check8_3 : sample.check ((6,49),9170) entries=true := by
  apply check_from_cache sample ((6,49),9170) cols8_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_4 : List Nat := columnHints% 54 6 50
private theorem check8_4 : sample.check ((6,50),8925) entries=true := by
  apply check_from_cache sample ((6,50),8925) cols8_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_5 : List Nat := columnHints% 54 6 51
private theorem check8_5 : sample.check ((6,51),8624) entries=true := by
  apply check_from_cache sample ((6,51),8624) cols8_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_6 : List Nat := columnHints% 54 6 52
private theorem check8_6 : sample.check ((6,52),8297) entries=true := by
  apply check_from_cache sample ((6,52),8297) cols8_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_7 : List Nat := columnHints% 54 7 31
private theorem check8_7 : sample.check ((7,31),8368) entries=true := by
  apply check_from_cache sample ((7,31),8368) cols8_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_8 : List Nat := columnHints% 54 7 32
private theorem check8_8 : sample.check ((7,32),8624) entries=true := by
  apply check_from_cache sample ((7,32),8624) cols8_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_9 : List Nat := columnHints% 54 7 33
private theorem check8_9 : sample.check ((7,33),8882) entries=true := by
  apply check_from_cache sample ((7,33),8882) cols8_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_10 : List Nat := columnHints% 54 7 34
private theorem check8_10 : sample.check ((7,34),9100) entries=true := by
  apply check_from_cache sample ((7,34),9100) cols8_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols8_11 : List Nat := columnHints% 54 7 35
private theorem check8_11 : sample.check ((7,35),9317) entries=true := by
  apply check_from_cache sample ((7,35),9317) cols8_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,46),9708) entries && (sample.check ((6,47),9560) entries && (sample.check ((6,48),9392) entries && (sample.check ((6,49),9170) entries && (sample.check ((6,50),8925) entries && (sample.check ((6,51),8624) entries && (sample.check ((6,52),8297) entries && (sample.check ((7,31),8368) entries && (sample.check ((7,32),8624) entries && (sample.check ((7,33),8882) entries && (sample.check ((7,34),9100) entries && (sample.check ((7,35),9317) entries && (true)))))))))))))=true
  simp only [check8_0,check8_1,check8_2,check8_3,check8_4,check8_5,check8_6,check8_7,check8_8,check8_9,check8_10,check8_11,Bool.true_and]
end Shortcuts.Appendix.N54
