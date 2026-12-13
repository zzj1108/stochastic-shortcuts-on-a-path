import Appendix.RC60Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N60
open Cert
private def cols11_0 : List Nat := columnHints% 60 11 37
private theorem check11_0 : sample.check ((11,37),12446) entries=true := by
  apply check_from_cache sample ((11,37),12446) cols11_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_1 : List Nat := columnHints% 60 11 38
private theorem check11_1 : sample.check ((11,38),12740) entries=true := by
  apply check_from_cache sample ((11,38),12740) cols11_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_2 : List Nat := columnHints% 60 11 39
private theorem check11_2 : sample.check ((11,39),13031) entries=true := by
  apply check_from_cache sample ((11,39),13031) cols11_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_3 : List Nat := columnHints% 60 11 40
private theorem check11_3 : sample.check ((11,40),13272) entries=true := by
  apply check_from_cache sample ((11,40),13272) cols11_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_4 : List Nat := columnHints% 60 11 41
private theorem check11_4 : sample.check ((11,41),13507) entries=true := by
  apply check_from_cache sample ((11,41),13507) cols11_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_5 : List Nat := columnHints% 60 11 42
private theorem check11_5 : sample.check ((11,42),13690) entries=true := by
  apply check_from_cache sample ((11,42),13690) cols11_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_6 : List Nat := columnHints% 60 11 43
private theorem check11_6 : sample.check ((11,43),13864) entries=true := by
  apply check_from_cache sample ((11,43),13864) cols11_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_7 : List Nat := columnHints% 60 11 44
private theorem check11_7 : sample.check ((11,44),13984) entries=true := by
  apply check_from_cache sample ((11,44),13984) cols11_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_8 : List Nat := columnHints% 60 11 45
private theorem check11_8 : sample.check ((11,45),14092) entries=true := by
  apply check_from_cache sample ((11,45),14092) cols11_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_9 : List Nat := columnHints% 60 11 46
private theorem check11_9 : sample.check ((11,46),14144) entries=true := by
  apply check_from_cache sample ((11,46),14144) cols11_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_10 : List Nat := columnHints% 60 11 47
private theorem check11_10 : sample.check ((11,47),14181) entries=true := by
  apply check_from_cache sample ((11,47),14181) cols11_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_11 : List Nat := columnHints% 60 11 48
private theorem check11_11 : sample.check ((11,48),14160) entries=true := by
  apply check_from_cache sample ((11,48),14160) cols11_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block11 : group11.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,37),12446) entries && (sample.check ((11,38),12740) entries && (sample.check ((11,39),13031) entries && (sample.check ((11,40),13272) entries && (sample.check ((11,41),13507) entries && (sample.check ((11,42),13690) entries && (sample.check ((11,43),13864) entries && (sample.check ((11,44),13984) entries && (sample.check ((11,45),14092) entries && (sample.check ((11,46),14144) entries && (sample.check ((11,47),14181) entries && (sample.check ((11,48),14160) entries && (true)))))))))))))=true
  simp only [check11_0,check11_1,check11_2,check11_3,check11_4,check11_5,check11_6,check11_7,check11_8,check11_9,check11_10,check11_11,Bool.true_and]
end Shortcuts.Appendix.N60
