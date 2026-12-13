import Appendix.RC50Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N50
open Cert
private def cols11_0 : List Nat := columnHints% 50 8 34
private theorem check11_0 : sample.check ((8,34),7706) entries=true := by
  apply check_from_cache sample ((8,34),7706) cols11_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_1 : List Nat := columnHints% 50 8 35
private theorem check11_1 : sample.check ((8,35),7826) entries=true := by
  apply check_from_cache sample ((8,35),7826) cols11_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_2 : List Nat := columnHints% 50 8 36
private theorem check11_2 : sample.check ((8,36),7939) entries=true := by
  apply check_from_cache sample ((8,36),7939) cols11_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_3 : List Nat := columnHints% 50 8 37
private theorem check11_3 : sample.check ((8,37),8008) entries=true := by
  apply check_from_cache sample ((8,37),8008) cols11_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_4 : List Nat := columnHints% 50 8 38
private theorem check11_4 : sample.check ((8,38),8067) entries=true := by
  apply check_from_cache sample ((8,38),8067) cols11_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_5 : List Nat := columnHints% 50 8 39
private theorem check11_5 : sample.check ((8,39),8080) entries=true := by
  apply check_from_cache sample ((8,39),8080) cols11_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_6 : List Nat := columnHints% 50 8 40
private theorem check11_6 : sample.check ((8,40),8080) entries=true := by
  apply check_from_cache sample ((8,40),8080) cols11_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_7 : List Nat := columnHints% 50 8 41
private theorem check11_7 : sample.check ((8,41),8032) entries=true := by
  apply check_from_cache sample ((8,41),8032) cols11_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_8 : List Nat := columnHints% 50 8 42
private theorem check11_8 : sample.check ((8,42),7968) entries=true := by
  apply check_from_cache sample ((8,42),7968) cols11_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_9 : List Nat := columnHints% 50 8 43
private theorem check11_9 : sample.check ((8,43),7854) entries=true := by
  apply check_from_cache sample ((8,43),7854) cols11_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_10 : List Nat := columnHints% 50 8 44
private theorem check11_10 : sample.check ((8,44),7721) entries=true := by
  apply check_from_cache sample ((8,44),7721) cols11_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_11 : List Nat := columnHints% 50 8 45
private theorem check11_11 : sample.check ((8,45),7536) entries=true := by
  apply check_from_cache sample ((8,45),7536) cols11_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block11 : group11.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,34),7706) entries && (sample.check ((8,35),7826) entries && (sample.check ((8,36),7939) entries && (sample.check ((8,37),8008) entries && (sample.check ((8,38),8067) entries && (sample.check ((8,39),8080) entries && (sample.check ((8,40),8080) entries && (sample.check ((8,41),8032) entries && (sample.check ((8,42),7968) entries && (sample.check ((8,43),7854) entries && (sample.check ((8,44),7721) entries && (sample.check ((8,45),7536) entries && (true)))))))))))))=true
  simp only [check11_0,check11_1,check11_2,check11_3,check11_4,check11_5,check11_6,check11_7,check11_8,check11_9,check11_10,check11_11,Bool.true_and]
end Shortcuts.Appendix.N50
