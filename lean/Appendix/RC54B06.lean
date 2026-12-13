import Appendix.RC54Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N54
open Cert
private def cols6_0 : List Nat := columnHints% 54 5 43
private theorem check6_0 : sample.check ((5,43),9735) entries=true := by
  apply check_from_cache sample ((5,43),9735) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_1 : List Nat := columnHints% 54 5 44
private theorem check6_1 : sample.check ((5,44),9690) entries=true := by
  apply check_from_cache sample ((5,44),9690) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_2 : List Nat := columnHints% 54 5 45
private theorem check6_2 : sample.check ((5,45),9630) entries=true := by
  apply check_from_cache sample ((5,45),9630) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_3 : List Nat := columnHints% 54 5 46
private theorem check6_3 : sample.check ((5,46),9520) entries=true := by
  apply check_from_cache sample ((5,46),9520) cols6_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_4 : List Nat := columnHints% 54 5 47
private theorem check6_4 : sample.check ((5,47),9392) entries=true := by
  apply check_from_cache sample ((5,47),9392) cols6_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_5 : List Nat := columnHints% 54 5 48
private theorem check6_5 : sample.check ((5,48),9212) entries=true := by
  apply check_from_cache sample ((5,48),9212) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 54 5 49
private theorem check6_6 : sample.check ((5,49),9011) entries=true := by
  apply check_from_cache sample ((5,49),9011) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 54 5 50
private theorem check6_7 : sample.check ((5,50),8756) entries=true := by
  apply check_from_cache sample ((5,50),8756) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_8 : List Nat := columnHints% 54 5 51
private theorem check6_8 : sample.check ((5,51),8477) entries=true := by
  apply check_from_cache sample ((5,51),8477) cols6_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_9 : List Nat := columnHints% 54 6 31
private theorem check6_9 : sample.check ((6,31),8264) entries=true := by
  apply check_from_cache sample ((6,31),8264) cols6_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_10 : List Nat := columnHints% 54 6 32
private theorem check6_10 : sample.check ((6,32),8532) entries=true := by
  apply check_from_cache sample ((6,32),8532) cols6_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_11 : List Nat := columnHints% 54 6 33
private theorem check6_11 : sample.check ((6,33),8762) entries=true := by
  apply check_from_cache sample ((6,33),8762) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,43),9735) entries && (sample.check ((5,44),9690) entries && (sample.check ((5,45),9630) entries && (sample.check ((5,46),9520) entries && (sample.check ((5,47),9392) entries && (sample.check ((5,48),9212) entries && (sample.check ((5,49),9011) entries && (sample.check ((5,50),8756) entries && (sample.check ((5,51),8477) entries && (sample.check ((6,31),8264) entries && (sample.check ((6,32),8532) entries && (sample.check ((6,33),8762) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N54
