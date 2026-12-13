import Appendix.RC12Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N12
open Cert
private def cols4_0 : List Nat := columnHints% 12 6 11
private theorem check4_0 : sample.check ((6,11),44) entries=true := by
  apply check_from_cache sample ((6,11),44) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check4_1 : sample.check ((7,9),24) entries=true := by decide +kernel
private theorem check4_2 : sample.check ((7,10),32) entries=true := by decide +kernel
private theorem check4_3 : sample.check ((7,11),33) entries=true := by decide +kernel
private theorem check4_4 : sample.check ((8,10),18) entries=true := by decide +kernel
private theorem check4_5 : sample.check ((8,11),18) entries=true := by decide +kernel
private theorem check4_6 : sample.check ((9,11),10) entries=true := by decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((6,11),44) entries && (sample.check ((7,9),24) entries && (sample.check ((7,10),32) entries && (sample.check ((7,11),33) entries && (sample.check ((8,10),18) entries && (sample.check ((8,11),18) entries && (sample.check ((9,11),10) entries && (true))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,Bool.true_and]
end Shortcuts.Appendix.N12
