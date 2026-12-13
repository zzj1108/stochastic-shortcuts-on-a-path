import Appendix.RC20Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N20
open Cert
private def cols11_0 : List Nat := columnHints% 20 9 18
private theorem check11_0 : sample.check ((9,18),312) entries=true := by
  apply check_from_cache sample ((9,18),312) cols11_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_1 : List Nat := columnHints% 20 9 19
private theorem check11_1 : sample.check ((9,19),280) entries=true := by
  apply check_from_cache sample ((9,19),280) cols11_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check11_2 : sample.check ((10,12),88) entries=true := by decide +kernel
private theorem check11_3 : sample.check ((10,13),154) entries=true := by decide +kernel
private theorem check11_4 : sample.check ((10,14),215) entries=true := by decide +kernel
private def cols11_5 : List Nat := columnHints% 20 10 15
private theorem check11_5 : sample.check ((10,15),252) entries=true := by
  apply check_from_cache sample ((10,15),252) cols11_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_6 : List Nat := columnHints% 20 10 16
private theorem check11_6 : sample.check ((10,16),281) entries=true := by
  apply check_from_cache sample ((10,16),281) cols11_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_7 : List Nat := columnHints% 20 10 17
private theorem check11_7 : sample.check ((10,17),284) entries=true := by
  apply check_from_cache sample ((10,17),284) cols11_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_8 : List Nat := columnHints% 20 10 18
private theorem check11_8 : sample.check ((10,18),276) entries=true := by
  apply check_from_cache sample ((10,18),276) cols11_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check11_9 : sample.check ((10,19),240) entries=true := by decide +kernel
private theorem check11_10 : sample.check ((11,13),84) entries=true := by decide +kernel
private theorem check11_11 : sample.check ((11,14),144) entries=true := by decide +kernel
theorem block11 : group11.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,18),312) entries && (sample.check ((9,19),280) entries && (sample.check ((10,12),88) entries && (sample.check ((10,13),154) entries && (sample.check ((10,14),215) entries && (sample.check ((10,15),252) entries && (sample.check ((10,16),281) entries && (sample.check ((10,17),284) entries && (sample.check ((10,18),276) entries && (sample.check ((10,19),240) entries && (sample.check ((11,13),84) entries && (sample.check ((11,14),144) entries && (true)))))))))))))=true
  simp only [check11_0,check11_1,check11_2,check11_3,check11_4,check11_5,check11_6,check11_7,check11_8,check11_9,check11_10,check11_11,Bool.true_and]
end Shortcuts.Appendix.N20
