import Appendix.RC53Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N53
open Cert
private def cols10_0 : List Nat := columnHints% 53 9 41
private theorem check10_0 : sample.check ((9,41),9685) entries=true := by
  apply check_from_cache sample ((9,41),9685) cols10_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_1 : List Nat := columnHints% 53 9 42
private theorem check10_1 : sample.check ((9,42),9680) entries=true := by
  apply check_from_cache sample ((9,42),9680) cols10_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_2 : List Nat := columnHints% 53 9 43
private theorem check10_2 : sample.check ((9,43),9660) entries=true := by
  apply check_from_cache sample ((9,43),9660) cols10_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_3 : List Nat := columnHints% 53 9 44
private theorem check10_3 : sample.check ((9,44),9588) entries=true := by
  apply check_from_cache sample ((9,44),9588) cols10_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_4 : List Nat := columnHints% 53 9 45
private theorem check10_4 : sample.check ((9,45),9498) entries=true := by
  apply check_from_cache sample ((9,45),9498) cols10_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_5 : List Nat := columnHints% 53 9 46
private theorem check10_5 : sample.check ((9,46),9354) entries=true := by
  apply check_from_cache sample ((9,46),9354) cols10_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_6 : List Nat := columnHints% 53 9 47
private theorem check10_6 : sample.check ((9,47),9189) entries=true := by
  apply check_from_cache sample ((9,47),9189) cols10_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_7 : List Nat := columnHints% 53 9 48
private theorem check10_7 : sample.check ((9,48),8968) entries=true := by
  apply check_from_cache sample ((9,48),8968) cols10_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_8 : List Nat := columnHints% 53 9 49
private theorem check10_8 : sample.check ((9,49),8723) entries=true := by
  apply check_from_cache sample ((9,49),8723) cols10_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_9 : List Nat := columnHints% 53 9 50
private theorem check10_9 : sample.check ((9,50),8420) entries=true := by
  apply check_from_cache sample ((9,50),8420) cols10_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_10 : List Nat := columnHints% 53 10 32
private theorem check10_10 : sample.check ((10,32),8336) entries=true := by
  apply check_from_cache sample ((10,32),8336) cols10_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols10_11 : List Nat := columnHints% 53 10 33
private theorem check10_11 : sample.check ((10,33),8580) entries=true := by
  apply check_from_cache sample ((10,33),8580) cols10_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block10 : group10.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,41),9685) entries && (sample.check ((9,42),9680) entries && (sample.check ((9,43),9660) entries && (sample.check ((9,44),9588) entries && (sample.check ((9,45),9498) entries && (sample.check ((9,46),9354) entries && (sample.check ((9,47),9189) entries && (sample.check ((9,48),8968) entries && (sample.check ((9,49),8723) entries && (sample.check ((9,50),8420) entries && (sample.check ((10,32),8336) entries && (sample.check ((10,33),8580) entries && (true)))))))))))))=true
  simp only [check10_0,check10_1,check10_2,check10_3,check10_4,check10_5,check10_6,check10_7,check10_8,check10_9,check10_10,check10_11,Bool.true_and]
end Shortcuts.Appendix.N53
