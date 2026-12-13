import Appendix.RC56Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N56
open Cert
private def cols5_0 : List Nat := columnHints% 56 10 48
private theorem check5_0 : sample.check ((10,48),11197) entries=true := by
  apply check_from_cache sample ((10,48),11197) cols5_0 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_1 : List Nat := columnHints% 56 10 49
private theorem check5_1 : sample.check ((10,49),11020) entries=true := by
  apply check_from_cache sample ((10,49),11020) cols5_1 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private theorem check5_2 : sample.check ((10,50),10820) entries=true := by decide +kernel
private theorem check5_3 : sample.check ((11,38),10868) entries=true := by decide +kernel
private def cols5_4 : List Nat := columnHints% 56 11 39
private theorem check5_4 : sample.check ((11,39),11059) entries=true := by
  apply check_from_cache sample ((11,39),11059) cols5_4 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_5 : List Nat := columnHints% 56 11 40
private theorem check5_5 : sample.check ((11,40),11200) entries=true := by
  apply check_from_cache sample ((11,40),11200) cols5_5 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_6 : List Nat := columnHints% 56 11 41
private theorem check5_6 : sample.check ((11,41),11331) entries=true := by
  apply check_from_cache sample ((11,41),11331) cols5_6 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_7 : List Nat := columnHints% 56 11 42
private theorem check5_7 : sample.check ((11,42),11410) entries=true := by
  apply check_from_cache sample ((11,42),11410) cols5_7 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_8 : List Nat := columnHints% 56 11 43
private theorem check5_8 : sample.check ((11,43),11476) entries=true := by
  apply check_from_cache sample ((11,43),11476) cols5_8 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_9 : List Nat := columnHints% 56 11 44
private theorem check5_9 : sample.check ((11,44),11488) entries=true := by
  apply check_from_cache sample ((11,44),11488) cols5_9 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_10 : List Nat := columnHints% 56 11 45
private theorem check5_10 : sample.check ((11,45),11484) entries=true := by
  apply check_from_cache sample ((11,45),11484) cols5_10 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
private def cols5_11 : List Nat := columnHints% 56 11 46
private theorem check5_11 : sample.check ((11,46),11424) entries=true := by
  apply check_from_cache sample ((11,46),11424) cols5_11 entries (by decide) (by decide) (by decide) inside
    pathBits unitBits triangleBits path_ok units_ok triangle_ok
  · decide +kernel
  · decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,48),11197) entries && (sample.check ((10,49),11020) entries && (sample.check ((10,50),10820) entries && (sample.check ((11,38),10868) entries && (sample.check ((11,39),11059) entries && (sample.check ((11,40),11200) entries && (sample.check ((11,41),11331) entries && (sample.check ((11,42),11410) entries && (sample.check ((11,43),11476) entries && (sample.check ((11,44),11488) entries && (sample.check ((11,45),11484) entries && (sample.check ((11,46),11424) entries && (true)))))))))))))=true
  simp only [check5_0,check5_1,check5_2,check5_3,check5_4,check5_5,check5_6,check5_7,check5_8,check5_9,check5_10,check5_11,Bool.true_and]
end Shortcuts.Appendix.N56
