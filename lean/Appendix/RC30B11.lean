import Appendix.RC30Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N30
open Cert
private def cols11_0 : List Nat := columnHints% 30 8 16
private theorem check11_0 : sample.check ((8,16),1094) entries=true := by
  apply check_from_cache sample ((8,16),1094) cols11_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_1 : List Nat := columnHints% 30 8 17
private theorem check11_1 : sample.check ((8,17),1208) entries=true := by
  apply check_from_cache sample ((8,17),1208) cols11_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_2 : List Nat := columnHints% 30 8 18
private theorem check11_2 : sample.check ((8,18),1322) entries=true := by
  apply check_from_cache sample ((8,18),1322) cols11_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_3 : List Nat := columnHints% 30 8 19
private theorem check11_3 : sample.check ((8,19),1410) entries=true := by
  apply check_from_cache sample ((8,19),1410) cols11_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_4 : List Nat := columnHints% 30 8 20
private theorem check11_4 : sample.check ((8,20),1495) entries=true := by
  apply check_from_cache sample ((8,20),1495) cols11_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_5 : List Nat := columnHints% 30 8 21
private theorem check11_5 : sample.check ((8,21),1552) entries=true := by
  apply check_from_cache sample ((8,21),1552) cols11_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_6 : List Nat := columnHints% 30 8 22
private theorem check11_6 : sample.check ((8,22),1603) entries=true := by
  apply check_from_cache sample ((8,22),1603) cols11_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_7 : List Nat := columnHints% 30 8 23
private theorem check11_7 : sample.check ((8,23),1624) entries=true := by
  apply check_from_cache sample ((8,23),1624) cols11_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_8 : List Nat := columnHints% 30 8 24
private theorem check11_8 : sample.check ((8,24),1636) entries=true := by
  apply check_from_cache sample ((8,24),1636) cols11_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_9 : List Nat := columnHints% 30 8 25
private theorem check11_9 : sample.check ((8,25),1616) entries=true := by
  apply check_from_cache sample ((8,25),1616) cols11_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_10 : List Nat := columnHints% 30 8 26
private theorem check11_10 : sample.check ((8,26),1584) entries=true := by
  apply check_from_cache sample ((8,26),1584) cols11_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols11_11 : List Nat := columnHints% 30 8 27
private theorem check11_11 : sample.check ((8,27),1518) entries=true := by
  apply check_from_cache sample ((8,27),1518) cols11_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block11 : group11.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,16),1094) entries && (sample.check ((8,17),1208) entries && (sample.check ((8,18),1322) entries && (sample.check ((8,19),1410) entries && (sample.check ((8,20),1495) entries && (sample.check ((8,21),1552) entries && (sample.check ((8,22),1603) entries && (sample.check ((8,23),1624) entries && (sample.check ((8,24),1636) entries && (sample.check ((8,25),1616) entries && (sample.check ((8,26),1584) entries && (sample.check ((8,27),1518) entries && (true)))))))))))))=true
  simp only [check11_0,check11_1,check11_2,check11_3,check11_4,check11_5,check11_6,check11_7,check11_8,check11_9,check11_10,check11_11,Bool.true_and]
end Shortcuts.Appendix.N30
