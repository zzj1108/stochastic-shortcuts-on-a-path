import Appendix.RC15Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N15
open Cert
private def cols6_0 : List Nat := columnHints% 15 7 11
private theorem check6_0 : sample.check ((7,11),108) entries=true := by
  apply check_from_cache sample ((7,11),108) cols6_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_1 : List Nat := columnHints% 15 7 12
private theorem check6_1 : sample.check ((7,12),118) entries=true := by
  apply check_from_cache sample ((7,12),118) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols6_2 : List Nat := columnHints% 15 7 13
private theorem check6_2 : sample.check ((7,13),121) entries=true := by
  apply check_from_cache sample ((7,13),121) cols6_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check6_3 : sample.check ((7,14),104) entries=true := by decide +kernel
private theorem check6_4 : sample.check ((8,10),45) entries=true := by decide +kernel
private theorem check6_5 : sample.check ((8,11),72) entries=true := by decide +kernel
private theorem check6_6 : sample.check ((8,12),93) entries=true := by decide +kernel
private theorem check6_7 : sample.check ((8,13),94) entries=true := by decide +kernel
private theorem check6_8 : sample.check ((8,14),86) entries=true := by decide +kernel
private theorem check6_9 : sample.check ((9,11),40) entries=true := by decide +kernel
private theorem check6_10 : sample.check ((9,12),60) entries=true := by decide +kernel
private theorem check6_11 : sample.check ((9,13),72) entries=true := by decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((7,11),108) entries && (sample.check ((7,12),118) entries && (sample.check ((7,13),121) entries && (sample.check ((7,14),104) entries && (sample.check ((8,10),45) entries && (sample.check ((8,11),72) entries && (sample.check ((8,12),93) entries && (sample.check ((8,13),94) entries && (sample.check ((8,14),86) entries && (sample.check ((9,11),40) entries && (sample.check ((9,12),60) entries && (sample.check ((9,13),72) entries && (true)))))))))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,check6_6,check6_7,check6_8,check6_9,check6_10,check6_11,Bool.true_and]
end Shortcuts.Appendix.N15
