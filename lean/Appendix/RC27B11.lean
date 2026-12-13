import Appendix.RC27Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N27
open Cert
private def cols11_0 : List Nat := columnHints% 27 10 20
private theorem check11_0 : sample.check ((10,20),995) entries=true := by
  apply check_from_cache sample ((10,20),995) cols11_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_1 : List Nat := columnHints% 27 10 21
private theorem check11_1 : sample.check ((10,21),1020) entries=true := by
  apply check_from_cache sample ((10,21),1020) cols11_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_2 : List Nat := columnHints% 27 10 22
private theorem check11_2 : sample.check ((10,22),1035) entries=true := by
  apply check_from_cache sample ((10,22),1035) cols11_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_3 : List Nat := columnHints% 27 10 23
private theorem check11_3 : sample.check ((10,23),1018) entries=true := by
  apply check_from_cache sample ((10,23),1018) cols11_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check11_4 : sample.check ((10,24),988) entries=true := by decide +kernel
private theorem check11_5 : sample.check ((10,25),924) entries=true := by decide +kernel
private theorem check11_6 : sample.check ((10,26),844) entries=true := by decide +kernel
private theorem check11_7 : sample.check ((11,18),776) entries=true := by decide +kernel
private theorem check11_8 : sample.check ((11,19),857) entries=true := by decide +kernel
private theorem check11_9 : sample.check ((11,20),908) entries=true := by decide +kernel
private theorem check11_10 : sample.check ((11,21),950) entries=true := by decide +kernel
private theorem check11_11 : sample.check ((11,22),960) entries=true := by decide +kernel
theorem block11 : group11.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,20),995) entries && (sample.check ((10,21),1020) entries && (sample.check ((10,22),1035) entries && (sample.check ((10,23),1018) entries && (sample.check ((10,24),988) entries && (sample.check ((10,25),924) entries && (sample.check ((10,26),844) entries && (sample.check ((11,18),776) entries && (sample.check ((11,19),857) entries && (sample.check ((11,20),908) entries && (sample.check ((11,21),950) entries && (sample.check ((11,22),960) entries && (true)))))))))))))=true
  simp only [check11_0,check11_1,check11_2,check11_3,check11_4,check11_5,check11_6,check11_7,check11_8,check11_9,check11_10,check11_11,Bool.true_and]
end Shortcuts.Appendix.N27
