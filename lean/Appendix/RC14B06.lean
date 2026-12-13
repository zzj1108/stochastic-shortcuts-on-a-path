import Appendix.RC14Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N14
open Cert
private theorem check6_0 : sample.check ((9,11),30) entries=true := by decide +kernel
private def cols6_1 : List Nat := columnHints% 14 9 12
private theorem check6_1 : sample.check ((9,12),40) entries=true := by
  apply check_from_cache sample ((9,12),40) cols6_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check6_2 : sample.check ((9,13),41) entries=true := by decide +kernel
private theorem check6_3 : sample.check ((10,12),22) entries=true := by decide +kernel
private theorem check6_4 : sample.check ((10,13),22) entries=true := by decide +kernel
private theorem check6_5 : sample.check ((11,13),12) entries=true := by decide +kernel
theorem block6 : group6.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,11),30) entries && (sample.check ((9,12),40) entries && (sample.check ((9,13),41) entries && (sample.check ((10,12),22) entries && (sample.check ((10,13),22) entries && (sample.check ((11,13),12) entries && (true)))))))=true
  simp only [check6_0,check6_1,check6_2,check6_3,check6_4,check6_5,Bool.true_and]
end Shortcuts.Appendix.N14
