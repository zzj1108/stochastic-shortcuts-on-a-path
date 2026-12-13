import Appendix.RC41Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N41
open Cert
private theorem check17_0 : sample.check ((14,28),3598) entries=true := by decide +kernel
private theorem check17_1 : sample.check ((14,29),3724) entries=true := by decide +kernel
private theorem check17_2 : sample.check ((14,30),3840) entries=true := by decide +kernel
private theorem check17_3 : sample.check ((14,31),3912) entries=true := by decide +kernel
private def cols17_4 : List Nat := columnHints% 41 14 32
private theorem check17_4 : sample.check ((14,32),3971) entries=true := by
  apply check_from_cache sample ((14,32),3971) cols17_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols17_5 : List Nat := columnHints% 41 14 33
private theorem check17_5 : sample.check ((14,33),3984) entries=true := by
  apply check_from_cache sample ((14,33),3984) cols17_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check17_6 : sample.check ((14,34),3981) entries=true := by decide +kernel
private theorem check17_7 : sample.check ((14,35),3930) entries=true := by decide +kernel
private theorem check17_8 : sample.check ((14,36),3860) entries=true := by decide +kernel
private theorem check17_9 : sample.check ((14,37),3740) entries=true := by decide +kernel
private theorem check17_10 : sample.check ((14,38),3598) entries=true := by decide +kernel
private theorem check17_11 : sample.check ((15,29),3559) entries=true := by decide +kernel
theorem block17 : group17.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((14,28),3598) entries && (sample.check ((14,29),3724) entries && (sample.check ((14,30),3840) entries && (sample.check ((14,31),3912) entries && (sample.check ((14,32),3971) entries && (sample.check ((14,33),3984) entries && (sample.check ((14,34),3981) entries && (sample.check ((14,35),3930) entries && (sample.check ((14,36),3860) entries && (sample.check ((14,37),3740) entries && (sample.check ((14,38),3598) entries && (sample.check ((15,29),3559) entries && (true)))))))))))))=true
  simp only [check17_0,check17_1,check17_2,check17_3,check17_4,check17_5,check17_6,check17_7,check17_8,check17_9,check17_10,check17_11,Bool.true_and]
end Shortcuts.Appendix.N41
