import Appendix.RC45Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N45
open Cert
private def cols1_0 : List Nat := columnHints% 45 3 37
private theorem check1_0 : sample.check ((3,37),5368) entries=true := by
  apply check_from_cache sample ((3,37),5368) cols1_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_1 : List Nat := columnHints% 45 3 38
private theorem check1_1 : sample.check ((3,38),5304) entries=true := by
  apply check_from_cache sample ((3,38),5304) cols1_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_2 : List Nat := columnHints% 45 3 39
private theorem check1_2 : sample.check ((3,39),5226) entries=true := by
  apply check_from_cache sample ((3,39),5226) cols1_2 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_3 : List Nat := columnHints% 45 4 29
private theorem check1_3 : sample.check ((4,29),5132) entries=true := by
  apply check_from_cache sample ((4,29),5132) cols1_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_4 : List Nat := columnHints% 45 4 30
private theorem check1_4 : sample.check ((4,30),5261) entries=true := by
  apply check_from_cache sample ((4,30),5261) cols1_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_5 : List Nat := columnHints% 45 4 31
private theorem check1_5 : sample.check ((4,31),5356) entries=true := by
  apply check_from_cache sample ((4,31),5356) cols1_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_6 : List Nat := columnHints% 45 4 32
private theorem check1_6 : sample.check ((4,32),5447) entries=true := by
  apply check_from_cache sample ((4,32),5447) cols1_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_7 : List Nat := columnHints% 45 4 33
private theorem check1_7 : sample.check ((4,33),5502) entries=true := by
  apply check_from_cache sample ((4,33),5502) cols1_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_8 : List Nat := columnHints% 45 4 34
private theorem check1_8 : sample.check ((4,34),5550) entries=true := by
  apply check_from_cache sample ((4,34),5550) cols1_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_9 : List Nat := columnHints% 45 4 35
private theorem check1_9 : sample.check ((4,35),5560) entries=true := by
  apply check_from_cache sample ((4,35),5560) cols1_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_10 : List Nat := columnHints% 45 4 36
private theorem check1_10 : sample.check ((4,36),5560) entries=true := by
  apply check_from_cache sample ((4,36),5560) cols1_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols1_11 : List Nat := columnHints% 45 4 37
private theorem check1_11 : sample.check ((4,37),5520) entries=true := by
  apply check_from_cache sample ((4,37),5520) cols1_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block1 : group1.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((3,37),5368) entries && (sample.check ((3,38),5304) entries && (sample.check ((3,39),5226) entries && (sample.check ((4,29),5132) entries && (sample.check ((4,30),5261) entries && (sample.check ((4,31),5356) entries && (sample.check ((4,32),5447) entries && (sample.check ((4,33),5502) entries && (sample.check ((4,34),5550) entries && (sample.check ((4,35),5560) entries && (sample.check ((4,36),5560) entries && (sample.check ((4,37),5520) entries && (true)))))))))))))=true
  simp only [check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,Bool.true_and]
end Shortcuts.Appendix.N45
