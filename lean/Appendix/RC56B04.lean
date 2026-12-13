import Appendix.RC56Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N56
open Cert
private def cols4_0 : List Nat := columnHints% 56 9 49
private theorem check4_0 : sample.check ((9,49),10976) entries=true := by
  apply check_from_cache sample ((9,49),10976) cols4_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check4_1 : sample.check ((9,50),10760) entries=true := by decide +kernel
private theorem check4_2 : sample.check ((10,38),10897) entries=true := by decide +kernel
private def cols4_3 : List Nat := columnHints% 56 10 39
private theorem check4_3 : sample.check ((10,39),11060) entries=true := by
  apply check_from_cache sample ((10,39),11060) cols4_3 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_4 : List Nat := columnHints% 56 10 40
private theorem check4_4 : sample.check ((10,40),11215) entries=true := by
  apply check_from_cache sample ((10,40),11215) cols4_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_5 : List Nat := columnHints% 56 10 41
private theorem check4_5 : sample.check ((10,41),11320) entries=true := by
  apply check_from_cache sample ((10,41),11320) cols4_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_6 : List Nat := columnHints% 56 10 42
private theorem check4_6 : sample.check ((10,42),11414) entries=true := by
  apply check_from_cache sample ((10,42),11414) cols4_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_7 : List Nat := columnHints% 56 10 43
private theorem check4_7 : sample.check ((10,43),11456) entries=true := by
  apply check_from_cache sample ((10,43),11456) cols4_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_8 : List Nat := columnHints% 56 10 44
private theorem check4_8 : sample.check ((10,44),11484) entries=true := by
  apply check_from_cache sample ((10,44),11484) cols4_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_9 : List Nat := columnHints% 56 10 45
private theorem check4_9 : sample.check ((10,45),11458) entries=true := by
  apply check_from_cache sample ((10,45),11458) cols4_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_10 : List Nat := columnHints% 56 10 46
private theorem check4_10 : sample.check ((10,46),11415) entries=true := by
  apply check_from_cache sample ((10,46),11415) cols4_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols4_11 : List Nat := columnHints% 56 10 47
private theorem check4_11 : sample.check ((10,47),11316) entries=true := by
  apply check_from_cache sample ((10,47),11316) cols4_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block4 : group4.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((9,49),10976) entries && (sample.check ((9,50),10760) entries && (sample.check ((10,38),10897) entries && (sample.check ((10,39),11060) entries && (sample.check ((10,40),11215) entries && (sample.check ((10,41),11320) entries && (sample.check ((10,42),11414) entries && (sample.check ((10,43),11456) entries && (sample.check ((10,44),11484) entries && (sample.check ((10,45),11458) entries && (sample.check ((10,46),11415) entries && (sample.check ((10,47),11316) entries && (true)))))))))))))=true
  simp only [check4_0,check4_1,check4_2,check4_3,check4_4,check4_5,check4_6,check4_7,check4_8,check4_9,check4_10,check4_11,Bool.true_and]
end Shortcuts.Appendix.N56
