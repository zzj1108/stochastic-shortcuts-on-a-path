import Appendix.RC60Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N60
open Cert
private def cols16_0 : List Nat := columnHints% 60 14 39
private theorem check16_0 : sample.check ((14,39),12752) entries=true := by
  apply check_from_cache sample ((14,39),12752) cols16_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_1 : List Nat := columnHints% 60 14 40
private theorem check16_1 : sample.check ((14,40),13046) entries=true := by
  apply check_from_cache sample ((14,40),13046) cols16_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_2 : List Nat := columnHints% 60 14 41
private theorem check16_2 : sample.check ((14,41),13286) entries=true := by
  apply check_from_cache sample ((14,41),13286) cols16_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_3 : List Nat := columnHints% 60 14 42
private theorem check16_3 : sample.check ((14,42),13517) entries=true := by
  apply check_from_cache sample ((14,42),13517) cols16_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_4 : List Nat := columnHints% 60 14 43
private theorem check16_4 : sample.check ((14,43),13692) entries=true := by
  apply check_from_cache sample ((14,43),13692) cols16_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_5 : List Nat := columnHints% 60 14 44
private theorem check16_5 : sample.check ((14,44),13855) entries=true := by
  apply check_from_cache sample ((14,44),13855) cols16_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_6 : List Nat := columnHints% 60 14 45
private theorem check16_6 : sample.check ((14,45),13960) entries=true := by
  apply check_from_cache sample ((14,45),13960) cols16_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_7 : List Nat := columnHints% 60 14 46
private theorem check16_7 : sample.check ((14,46),14050) entries=true := by
  apply check_from_cache sample ((14,46),14050) cols16_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_8 : List Nat := columnHints% 60 14 47
private theorem check16_8 : sample.check ((14,47),14080) entries=true := by
  apply check_from_cache sample ((14,47),14080) cols16_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_9 : List Nat := columnHints% 60 14 48
private theorem check16_9 : sample.check ((14,48),14092) entries=true := by
  apply check_from_cache sample ((14,48),14092) cols16_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_10 : List Nat := columnHints% 60 14 49
private theorem check16_10 : sample.check ((14,49),14042) entries=true := by
  apply check_from_cache sample ((14,49),14042) cols16_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols16_11 : List Nat := columnHints% 60 14 50
private theorem check16_11 : sample.check ((14,50),13971) entries=true := by
  apply check_from_cache sample ((14,50),13971) cols16_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block16 : group16.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((14,39),12752) entries && (sample.check ((14,40),13046) entries && (sample.check ((14,41),13286) entries && (sample.check ((14,42),13517) entries && (sample.check ((14,43),13692) entries && (sample.check ((14,44),13855) entries && (sample.check ((14,45),13960) entries && (sample.check ((14,46),14050) entries && (sample.check ((14,47),14080) entries && (sample.check ((14,48),14092) entries && (sample.check ((14,49),14042) entries && (sample.check ((14,50),13971) entries && (true)))))))))))))=true
  simp only [check16_0,check16_1,check16_2,check16_3,check16_4,check16_5,check16_6,check16_7,check16_8,check16_9,check16_10,check16_11,Bool.true_and]
end Shortcuts.Appendix.N60
