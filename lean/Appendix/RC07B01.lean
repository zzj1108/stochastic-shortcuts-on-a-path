import Appendix.RC07Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N7
open Cert
private def cols1_0 : List Nat := columnHints% 7 3 5
private theorem check1_0 : sample.check ((3,5),8) entries=true := by
  apply check_from_cache sample ((3,5),8) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 7 3 6
private theorem check1_1 : sample.check ((3,6),8) entries=true := by
  apply check_from_cache sample ((3,6),8) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check1_2 : sample.check ((4,6),5) entries=true := by decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,5),8) entries && (sample.check ((3,6),8) entries && (sample.check ((4,6),5) entries && (true))))=true
  simp only [check1_0,check1_1,check1_2,Bool.true_and]
end Shortcuts.Appendix.N7
