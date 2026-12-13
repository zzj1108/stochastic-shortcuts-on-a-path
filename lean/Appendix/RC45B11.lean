import Appendix.RC45Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N45
open Cert
private def cols11_0 : List Nat := columnHints% 45 12 34
private theorem check11_0 : sample.check ((12,34),5688) entries=true := by
  apply check_from_cache sample ((12,34),5688) cols11_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_1 : List Nat := columnHints% 45 12 35
private theorem check11_1 : sample.check ((12,35),5720) entries=true := by
  apply check_from_cache sample ((12,35),5720) cols11_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_2 : List Nat := columnHints% 45 12 36
private theorem check11_2 : sample.check ((12,36),5738) entries=true := by
  apply check_from_cache sample ((12,36),5738) cols11_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_3 : List Nat := columnHints% 45 12 37
private theorem check11_3 : sample.check ((12,37),5708) entries=true := by
  apply check_from_cache sample ((12,37),5708) cols11_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_4 : List Nat := columnHints% 45 12 38
private theorem check11_4 : sample.check ((12,38),5661) entries=true := by
  apply check_from_cache sample ((12,38),5661) cols11_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_5 : List Nat := columnHints% 45 12 39
private theorem check11_5 : sample.check ((12,39),5564) entries=true := by
  apply check_from_cache sample ((12,39),5564) cols11_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_6 : List Nat := columnHints% 45 12 40
private theorem check11_6 : sample.check ((12,40),5447) entries=true := by
  apply check_from_cache sample ((12,40),5447) cols11_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check11_7 : sample.check ((12,41),5278) entries=true := by decide +kernel
private theorem check11_8 : sample.check ((13,31),5264) entries=true := by decide +kernel
private def cols11_9 : List Nat := columnHints% 45 13 32
private theorem check11_9 : sample.check ((13,32),5388) entries=true := by
  apply check_from_cache sample ((13,32),5388) cols11_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_10 : List Nat := columnHints% 45 13 33
private theorem check11_10 : sample.check ((13,33),5502) entries=true := by
  apply check_from_cache sample ((13,33),5502) cols11_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_11 : List Nat := columnHints% 45 13 34
private theorem check11_11 : sample.check ((13,34),5570) entries=true := by
  apply check_from_cache sample ((13,34),5570) cols11_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block11 : group11.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,34),5688) entries && (sample.check ((12,35),5720) entries && (sample.check ((12,36),5738) entries && (sample.check ((12,37),5708) entries && (sample.check ((12,38),5661) entries && (sample.check ((12,39),5564) entries && (sample.check ((12,40),5447) entries && (sample.check ((12,41),5278) entries && (sample.check ((13,31),5264) entries && (sample.check ((13,32),5388) entries && (sample.check ((13,33),5502) entries && (sample.check ((13,34),5570) entries && (true)))))))))))))=true
  simp only [check11_0,check11_1,check11_2,check11_3,check11_4,check11_5,check11_6,check11_7,check11_8,check11_9,check11_10,check11_11,Bool.true_and]
end Shortcuts.Appendix.N45
