import Appendix.RC51Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N51
open Cert
private def cols11_0 : List Nat := columnHints% 51 10 34
private theorem check11_0 : sample.check ((10,34),8074) entries=true := by
  apply check_from_cache sample ((10,34),8074) cols11_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_1 : List Nat := columnHints% 51 10 35
private theorem check11_1 : sample.check ((10,35),8228) entries=true := by
  apply check_from_cache sample ((10,35),8228) cols11_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_2 : List Nat := columnHints% 51 10 36
private theorem check11_2 : sample.check ((10,36),8375) entries=true := by
  apply check_from_cache sample ((10,36),8375) cols11_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_3 : List Nat := columnHints% 51 10 37
private theorem check11_3 : sample.check ((10,37),8476) entries=true := by
  apply check_from_cache sample ((10,37),8476) cols11_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_4 : List Nat := columnHints% 51 10 38
private theorem check11_4 : sample.check ((10,38),8567) entries=true := by
  apply check_from_cache sample ((10,38),8567) cols11_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_5 : List Nat := columnHints% 51 10 39
private theorem check11_5 : sample.check ((10,39),8610) entries=true := by
  apply check_from_cache sample ((10,39),8610) cols11_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_6 : List Nat := columnHints% 51 10 40
private theorem check11_6 : sample.check ((10,40),8640) entries=true := by
  apply check_from_cache sample ((10,40),8640) cols11_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_7 : List Nat := columnHints% 51 10 41
private theorem check11_7 : sample.check ((10,41),8620) entries=true := by
  apply check_from_cache sample ((10,41),8620) cols11_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_8 : List Nat := columnHints% 51 10 42
private theorem check11_8 : sample.check ((10,42),8584) entries=true := by
  apply check_from_cache sample ((10,42),8584) cols11_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_9 : List Nat := columnHints% 51 10 43
private theorem check11_9 : sample.check ((10,43),8496) entries=true := by
  apply check_from_cache sample ((10,43),8496) cols11_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_10 : List Nat := columnHints% 51 10 44
private theorem check11_10 : sample.check ((10,44),8389) entries=true := by
  apply check_from_cache sample ((10,44),8389) cols11_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_11 : List Nat := columnHints% 51 10 45
private theorem check11_11 : sample.check ((10,45),8228) entries=true := by
  apply check_from_cache sample ((10,45),8228) cols11_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block11 : group11.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,34),8074) entries && (sample.check ((10,35),8228) entries && (sample.check ((10,36),8375) entries && (sample.check ((10,37),8476) entries && (sample.check ((10,38),8567) entries && (sample.check ((10,39),8610) entries && (sample.check ((10,40),8640) entries && (sample.check ((10,41),8620) entries && (sample.check ((10,42),8584) entries && (sample.check ((10,43),8496) entries && (sample.check ((10,44),8389) entries && (sample.check ((10,45),8228) entries && (true)))))))))))))=true
  simp only [check11_0,check11_1,check11_2,check11_3,check11_4,check11_5,check11_6,check11_7,check11_8,check11_9,check11_10,check11_11,Bool.true_and]
end Shortcuts.Appendix.N51
