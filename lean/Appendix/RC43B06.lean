import Appendix.RC43Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N43
open Cert
private def cols6_0 : List Nat := columnHints% 43 5 39
private theorem check6_0 : sample.check ((5,39),4592) entries=true := by
  apply check_from_cache sample ((5,39),4592) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_1 : List Nat := columnHints% 43 5 40
private theorem check6_1 : sample.check ((5,40),4420) entries=true := by
  apply check_from_cache sample ((5,40),4420) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_2 : List Nat := columnHints% 43 5 41
private theorem check6_2 : sample.check ((5,41),4228) entries=true := by
  apply check_from_cache sample ((5,41),4228) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_3 : List Nat := columnHints% 43 6 25
private theorem check6_3 : sample.check ((6,25),4236) entries=true := by
  apply check_from_cache sample ((6,25),4236) cols6_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_4 : List Nat := columnHints% 43 6 26
private theorem check6_4 : sample.check ((6,26),4409) entries=true := by
  apply check_from_cache sample ((6,26),4409) cols6_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_5 : List Nat := columnHints% 43 6 27
private theorem check6_5 : sample.check ((6,27),4550) entries=true := by
  apply check_from_cache sample ((6,27),4550) cols6_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_6 : List Nat := columnHints% 43 6 28
private theorem check6_6 : sample.check ((6,28),4690) entries=true := by
  apply check_from_cache sample ((6,28),4690) cols6_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_7 : List Nat := columnHints% 43 6 29
private theorem check6_7 : sample.check ((6,29),4796) entries=true := by
  apply check_from_cache sample ((6,29),4796) cols6_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_8 : List Nat := columnHints% 43 6 30
private theorem check6_8 : sample.check ((6,30),4898) entries=true := by
  apply check_from_cache sample ((6,30),4898) cols6_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_9 : List Nat := columnHints% 43 6 31
private theorem check6_9 : sample.check ((6,31),4964) entries=true := by
  apply check_from_cache sample ((6,31),4964) cols6_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_10 : List Nat := columnHints% 43 6 32
private theorem check6_10 : sample.check ((6,32),5023) entries=true := by
  apply check_from_cache sample ((6,32),5023) cols6_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_11 : List Nat := columnHints% 43 6 33
private theorem check6_11 : sample.check ((6,33),5044) entries=true := by
  apply check_from_cache sample ((6,33),5044) cols6_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,39),4592) entries && (sample.check ((5,40),4420) entries && (sample.check ((5,41),4228) entries && (sample.check ((6,25),4236) entries && (sample.check ((6,26),4409) entries && (sample.check ((6,27),4550) entries && (sample.check ((6,28),4690) entries && (sample.check ((6,29),4796) entries && (sample.check ((6,30),4898) entries && (sample.check ((6,31),4964) entries && (sample.check ((6,32),5023) entries && (sample.check ((6,33),5044) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N43
