import Appendix.RC59Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N59
open Cert
private theorem check22_0 : sample.check ((17,54),11910) entries=true := by decide +kernel
private theorem check22_1 : sample.check ((18,40),11666) entries=true := by decide +kernel
private theorem check22_2 : sample.check ((18,41),11924) entries=true := by decide +kernel
private theorem check22_3 : sample.check ((18,42),12170) entries=true := by decide +kernel
private def cols22_4 : List Nat := columnHints% 59 18 43
private theorem check22_4 : sample.check ((18,43),12356) entries=true := by
  apply check_from_cache sample ((18,43),12356) cols22_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_5 : List Nat := columnHints% 59 18 44
private theorem check22_5 : sample.check ((18,44),12527) entries=true := by
  apply check_from_cache sample ((18,44),12527) cols22_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_6 : List Nat := columnHints% 59 18 45
private theorem check22_6 : sample.check ((18,45),12636) entries=true := by
  apply check_from_cache sample ((18,45),12636) cols22_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_7 : List Nat := columnHints% 59 18 46
private theorem check22_7 : sample.check ((18,46),12727) entries=true := by
  apply check_from_cache sample ((18,46),12727) cols22_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_8 : List Nat := columnHints% 59 18 47
private theorem check22_8 : sample.check ((18,47),12754) entries=true := by
  apply check_from_cache sample ((18,47),12754) cols22_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_9 : List Nat := columnHints% 59 18 48
private theorem check22_9 : sample.check ((18,48),12760) entries=true := by
  apply check_from_cache sample ((18,48),12760) cols22_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_10 : List Nat := columnHints% 59 18 49
private theorem check22_10 : sample.check ((18,49),12700) entries=true := by
  apply check_from_cache sample ((18,49),12700) cols22_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols22_11 : List Nat := columnHints% 59 18 50
private theorem check22_11 : sample.check ((18,50),12616) entries=true := by
  apply check_from_cache sample ((18,50),12616) cols22_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block22 : group22.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((17,54),11910) entries && (sample.check ((18,40),11666) entries && (sample.check ((18,41),11924) entries && (sample.check ((18,42),12170) entries && (sample.check ((18,43),12356) entries && (sample.check ((18,44),12527) entries && (sample.check ((18,45),12636) entries && (sample.check ((18,46),12727) entries && (sample.check ((18,47),12754) entries && (sample.check ((18,48),12760) entries && (sample.check ((18,49),12700) entries && (sample.check ((18,50),12616) entries && (true)))))))))))))=true
  simp only [check22_0,check22_1,check22_2,check22_3,check22_4,check22_5,check22_6,check22_7,check22_8,check22_9,check22_10,check22_11,Bool.true_and]
end Shortcuts.Appendix.N59
