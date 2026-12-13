import Appendix.RC48Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N48
open Cert
private def cols3_0 : List Nat := columnHints% 48 4 41
private theorem check3_0 : sample.check ((4,41),6564) entries=true := by
  apply check_from_cache sample ((4,41),6564) cols3_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_1 : List Nat := columnHints% 48 4 42
private theorem check3_1 : sample.check ((4,42),6459) entries=true := by
  apply check_from_cache sample ((4,42),6459) cols3_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_2 : List Nat := columnHints% 48 4 43
private theorem check3_2 : sample.check ((4,43),6308) entries=true := by
  apply check_from_cache sample ((4,43),6308) cols3_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_3 : List Nat := columnHints% 48 4 44
private theorem check3_3 : sample.check ((4,44),6138) entries=true := by
  apply check_from_cache sample ((4,44),6138) cols3_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_4 : List Nat := columnHints% 48 5 29
private theorem check3_4 : sample.check ((5,29),6032) entries=true := by
  apply check_from_cache sample ((5,29),6032) cols3_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_5 : List Nat := columnHints% 48 5 30
private theorem check3_5 : sample.check ((5,30),6200) entries=true := by
  apply check_from_cache sample ((5,30),6200) cols3_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_6 : List Nat := columnHints% 48 5 31
private theorem check3_6 : sample.check ((5,31),6368) entries=true := by
  apply check_from_cache sample ((5,31),6368) cols3_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_7 : List Nat := columnHints% 48 5 32
private theorem check3_7 : sample.check ((5,32),6500) entries=true := by
  apply check_from_cache sample ((5,32),6500) cols3_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_8 : List Nat := columnHints% 48 5 33
private theorem check3_8 : sample.check ((5,33),6629) entries=true := by
  apply check_from_cache sample ((5,33),6629) cols3_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_9 : List Nat := columnHints% 48 5 34
private theorem check3_9 : sample.check ((5,34),6720) entries=true := by
  apply check_from_cache sample ((5,34),6720) cols3_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_10 : List Nat := columnHints% 48 5 35
private theorem check3_10 : sample.check ((5,35),6805) entries=true := by
  apply check_from_cache sample ((5,35),6805) cols3_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols3_11 : List Nat := columnHints% 48 5 36
private theorem check3_11 : sample.check ((5,36),6850) entries=true := by
  apply check_from_cache sample ((5,36),6850) cols3_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block3 : group3.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((4,41),6564) entries && (sample.check ((4,42),6459) entries && (sample.check ((4,43),6308) entries && (sample.check ((4,44),6138) entries && (sample.check ((5,29),6032) entries && (sample.check ((5,30),6200) entries && (sample.check ((5,31),6368) entries && (sample.check ((5,32),6500) entries && (sample.check ((5,33),6629) entries && (sample.check ((5,34),6720) entries && (sample.check ((5,35),6805) entries && (sample.check ((5,36),6850) entries && (true)))))))))))))=true
  simp only [check3_0,check3_1,check3_2,check3_3,check3_4,check3_5,check3_6,check3_7,check3_8,check3_9,check3_10,check3_11,Bool.true_and]
end Shortcuts.Appendix.N48
