import Appendix.RC51Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N51
open Cert
private def cols7_0 : List Nat := columnHints% 51 7 42
private theorem check7_0 : sample.check ((7,42),8432) entries=true := by
  apply check_from_cache sample ((7,42),8432) cols7_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_1 : List Nat := columnHints% 51 7 43
private theorem check7_1 : sample.check ((7,43),8360) entries=true := by
  apply check_from_cache sample ((7,43),8360) cols7_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_2 : List Nat := columnHints% 51 7 44
private theorem check7_2 : sample.check ((7,44),8238) entries=true := by
  apply check_from_cache sample ((7,44),8238) cols7_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_3 : List Nat := columnHints% 51 7 45
private theorem check7_3 : sample.check ((7,45),8097) entries=true := by
  apply check_from_cache sample ((7,45),8097) cols7_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_4 : List Nat := columnHints% 51 7 46
private theorem check7_4 : sample.check ((7,46),7904) entries=true := by
  apply check_from_cache sample ((7,46),7904) cols7_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_5 : List Nat := columnHints% 51 7 47
private theorem check7_5 : sample.check ((7,47),7689) entries=true := by
  apply check_from_cache sample ((7,47),7689) cols7_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_6 : List Nat := columnHints% 51 7 48
private theorem check7_6 : sample.check ((7,48),7420) entries=true := by
  apply check_from_cache sample ((7,48),7420) cols7_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_7 : List Nat := columnHints% 51 8 30
private theorem check7_7 : sample.check ((8,30),7254) entries=true := by
  apply check_from_cache sample ((8,30),7254) cols7_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_8 : List Nat := columnHints% 51 8 31
private theorem check7_8 : sample.check ((8,31),7480) entries=true := by
  apply check_from_cache sample ((8,31),7480) cols7_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_9 : List Nat := columnHints% 51 8 32
private theorem check7_9 : sample.check ((8,32),7706) entries=true := by
  apply check_from_cache sample ((8,32),7706) cols7_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_10 : List Nat := columnHints% 51 8 33
private theorem check7_10 : sample.check ((8,33),7892) entries=true := by
  apply check_from_cache sample ((8,33),7892) cols7_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols7_11 : List Nat := columnHints% 51 8 34
private theorem check7_11 : sample.check ((8,34),8075) entries=true := by
  apply check_from_cache sample ((8,34),8075) cols7_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,42),8432) entries && (sample.check ((7,43),8360) entries && (sample.check ((7,44),8238) entries && (sample.check ((7,45),8097) entries && (sample.check ((7,46),7904) entries && (sample.check ((7,47),7689) entries && (sample.check ((7,48),7420) entries && (sample.check ((8,30),7254) entries && (sample.check ((8,31),7480) entries && (sample.check ((8,32),7706) entries && (sample.check ((8,33),7892) entries && (sample.check ((8,34),8075) entries && (true)))))))))))))=true
  simp only [check7_0,check7_1,check7_2,check7_3,check7_4,check7_5,check7_6,check7_7,check7_8,check7_9,check7_10,check7_11,Bool.true_and]
end Shortcuts.Appendix.N51
