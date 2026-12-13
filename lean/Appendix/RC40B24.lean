import Appendix.RC40Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N40
open Cert
private theorem check24_0 : sample.check ((17,35),3142) entries=true := by decide +kernel
private theorem check24_1 : sample.check ((17,36),3048) entries=true := by decide +kernel
private theorem check24_2 : sample.check ((17,37),2931) entries=true := by decide +kernel
private theorem check24_3 : sample.check ((18,31),2932) entries=true := by decide +kernel
private theorem check24_4 : sample.check ((18,32),3003) entries=true := by decide +kernel
private theorem check24_5 : sample.check ((18,33),3024) entries=true := by decide +kernel
private theorem check24_6 : sample.check ((18,34),3026) entries=true := by decide +kernel
private theorem check24_7 : sample.check ((18,35),2976) entries=true := by decide +kernel
private theorem check24_8 : sample.check ((18,36),2904) entries=true := by decide +kernel
theorem block24 : group24.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((17,35),3142) entries && (sample.check ((17,36),3048) entries && (sample.check ((17,37),2931) entries && (sample.check ((18,31),2932) entries && (sample.check ((18,32),3003) entries && (sample.check ((18,33),3024) entries && (sample.check ((18,34),3026) entries && (sample.check ((18,35),2976) entries && (sample.check ((18,36),2904) entries && (true))))))))))=true
  simp only [check24_0,check24_1,check24_2,check24_3,check24_4,check24_5,check24_6,check24_7,check24_8,Bool.true_and]
end Shortcuts.Appendix.N40
