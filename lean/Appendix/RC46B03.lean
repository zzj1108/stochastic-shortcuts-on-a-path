import Appendix.RC46Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N46
open Cert
private def cols3_0 : List Nat := columnHints% 46 9 38
private theorem check3_0 : sample.check ((9,38),6244) entries=true := by
  apply check_from_cache sample ((9,38),6244) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 46 9 39
private theorem check3_1 : sample.check ((9,39),6181) entries=true := by
  apply check_from_cache sample ((9,39),6181) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check3_2 : sample.check ((9,40),6070) entries=true := by decide +kernel
private theorem check3_3 : sample.check ((10,32),6019) entries=true := by decide +kernel
private theorem check3_4 : sample.check ((10,33),6116) entries=true := by decide +kernel
private def cols3_5 : List Nat := columnHints% 46 10 34
private theorem check3_5 : sample.check ((10,34),6204) entries=true := by
  apply check_from_cache sample ((10,34),6204) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 46 10 35
private theorem check3_6 : sample.check ((10,35),6248) entries=true := by
  apply check_from_cache sample ((10,35),6248) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 46 10 36
private theorem check3_7 : sample.check ((10,36),6280) entries=true := by
  apply check_from_cache sample ((10,36),6280) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 46 10 37
private theorem check3_8 : sample.check ((10,37),6266) entries=true := by
  apply check_from_cache sample ((10,37),6266) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 46 10 38
private theorem check3_9 : sample.check ((10,38),6237) entries=true := by
  apply check_from_cache sample ((10,38),6237) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 46 10 39
private theorem check3_10 : sample.check ((10,39),6160) entries=true := by
  apply check_from_cache sample ((10,39),6160) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check3_11 : sample.check ((10,40),6065) entries=true := by decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,38),6244) entries && (sample.check ((9,39),6181) entries && (sample.check ((9,40),6070) entries && (sample.check ((10,32),6019) entries && (sample.check ((10,33),6116) entries && (sample.check ((10,34),6204) entries && (sample.check ((10,35),6248) entries && (sample.check ((10,36),6280) entries && (sample.check ((10,37),6266) entries && (sample.check ((10,38),6237) entries && (sample.check ((10,39),6160) entries && (sample.check ((10,40),6065) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N46
