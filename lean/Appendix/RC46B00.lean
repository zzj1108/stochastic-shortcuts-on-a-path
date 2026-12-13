import Appendix.RC46Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N46
open Cert
private theorem check0_0 : sample.check ((5,34),6020) entries=true := by decide +kernel
private theorem check0_1 : sample.check ((5,35),6065) entries=true := by decide +kernel
private theorem check0_2 : sample.check ((5,36),6070) entries=true := by decide +kernel
private theorem check0_3 : sample.check ((5,37),6064) entries=true := by decide +kernel
private theorem check0_4 : sample.check ((5,38),6016) entries=true := by decide +kernel
private theorem check0_5 : sample.check ((6,33),6058) entries=true := by decide +kernel
private def cols0_6 : List Nat := columnHints% 46 6 34
private theorem check0_6 : sample.check ((6,34),6129) entries=true := by
  apply check_from_cache sample ((6,34),6129) cols0_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_7 : List Nat := columnHints% 46 6 35
private theorem check0_7 : sample.check ((6,35),6160) entries=true := by
  apply check_from_cache sample ((6,35),6160) cols0_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_8 : List Nat := columnHints% 46 6 36
private theorem check0_8 : sample.check ((6,36),6181) entries=true := by
  apply check_from_cache sample ((6,36),6181) cols0_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_9 : List Nat := columnHints% 46 6 37
private theorem check0_9 : sample.check ((6,37),6160) entries=true := by
  apply check_from_cache sample ((6,37),6160) cols0_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols0_10 : List Nat := columnHints% 46 6 38
private theorem check0_10 : sample.check ((6,38),6126) entries=true := by
  apply check_from_cache sample ((6,38),6126) cols0_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check0_11 : sample.check ((6,39),6048) entries=true := by decide +kernel
theorem block0 : group0.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((5,34),6020) entries && (sample.check ((5,35),6065) entries && (sample.check ((5,36),6070) entries && (sample.check ((5,37),6064) entries && (sample.check ((5,38),6016) entries && (sample.check ((6,33),6058) entries && (sample.check ((6,34),6129) entries && (sample.check ((6,35),6160) entries && (sample.check ((6,36),6181) entries && (sample.check ((6,37),6160) entries && (sample.check ((6,38),6126) entries && (sample.check ((6,39),6048) entries && (true)))))))))))))=true
  simp only [check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,Bool.true_and]
end Shortcuts.Appendix.N46
