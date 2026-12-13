import Appendix.RC25Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N25
open Cert
private theorem check11_0 : sample.check ((11,17),561) entries=true := by decide +kernel
private theorem check11_1 : sample.check ((11,18),620) entries=true := by decide +kernel
private theorem check11_2 : sample.check ((11,19),671) entries=true := by decide +kernel
private theorem check11_3 : sample.check ((11,20),692) entries=true := by decide +kernel
private theorem check11_4 : sample.check ((11,21),702) entries=true := by decide +kernel
private theorem check11_5 : sample.check ((11,22),680) entries=true := by decide +kernel
private theorem check11_6 : sample.check ((11,23),644) entries=true := by decide +kernel
private theorem check11_7 : sample.check ((11,24),574) entries=true := by decide +kernel
private theorem check11_8 : sample.check ((12,19),584) entries=true := by decide +kernel
private theorem check11_9 : sample.check ((12,20),622) entries=true := by decide +kernel
private theorem check11_10 : sample.check ((12,21),628) entries=true := by decide +kernel
private theorem check11_11 : sample.check ((12,22),621) entries=true := by decide +kernel
theorem block11 : group11.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,17),561) entries && (sample.check ((11,18),620) entries && (sample.check ((11,19),671) entries && (sample.check ((11,20),692) entries && (sample.check ((11,21),702) entries && (sample.check ((11,22),680) entries && (sample.check ((11,23),644) entries && (sample.check ((11,24),574) entries && (sample.check ((12,19),584) entries && (sample.check ((12,20),622) entries && (sample.check ((12,21),628) entries && (sample.check ((12,22),621) entries && (true)))))))))))))=true
  simp only [check11_0,check11_1,check11_2,check11_3,check11_4,check11_5,check11_6,check11_7,check11_8,check11_9,check11_10,check11_11,Bool.true_and]
end Shortcuts.Appendix.N25
